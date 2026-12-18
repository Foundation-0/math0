// Independent integer replay of the minimum overlap witness.
// g++ -std=c++17 -O3 -pthread ntt.cpp -o ntt
// ./ntt heights.bin expected_peak expected_lag
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <functional>
#include <future>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using u128 = unsigned __int128;
using Heights = std::vector<u64>;
using Residues = std::vector<u32>;

constexpr int N = 7012352;
constexpr u64 D = u64(1) << 53;

void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}

std::string decimal(u128 x) {
    std::string digits;
    do {
        digits += char('0' + x % 10);
        x /= 10;
    } while (x);
    return {digits.rbegin(), digits.rend()};
}

Heights read_heights(const char *path) {
    std::ifstream input(path, std::ios::binary);
    std::vector<unsigned char> bytes(8 * N);
    require(bool(input.read(reinterpret_cast<char *>(bytes.data()), 8 * N)),
            "missing or short file");
    require(input.peek() == std::char_traits<char>::eof() && !input.bad(),
            "trailing bytes or read error");
    Heights h(N);
    u128 sum = 0;
    for (int i = 0; i < N; ++i) {
        for (int b = 0; b < 8; ++b) h[i] |= u64(bytes[8*i + b]) << (8*b);
        require(h[i] <= D, "height out of range");
        sum += h[i];
    }
    require(sum * 2 == u128(N) * D, "wrong mass");
    return h;
}

u32 power(u64 x, u32 e, u32 p) {
    u64 y = 1;
    while (e) {
        if (e & 1) y = y*x % p;
        x = x*x % p;
        e >>= 1;
    }
    return u32(y);
}

// A(k) = sum_i H[i] H[i+k], without cyclic wrap. Each p is below 2^31,
// so the butterfly sums fit in u32 and products fit in u64.
template<u32 p, u32 base>
Residues autocorrelation(const Heights &h) {
    for (u32 d = 2; d*d <= p; ++d) require(p % d != 0, "composite modulus");
    int length = 1;
    while (length < 2 * int(h.size()) - 1) length *= 2;
    require((p-1) % length == 0, "unsupported transform length");
    u32 root = power(base, (p-1) / length, p);
    require(power(root, length/2, p) == p-1, "wrong root order");

    Residues x(length), w(length);
    for (int i = 0; i < int(h.size()); ++i) x[i] = h[i] % p;
    // w[m+j] = root^(j*length/(2*m)) for 0 <= j < m.
    for (int m = length/2; m; m /= 2) {
        u32 step = power(root, length / (2*m), p);
        w[m] = 1;
        for (int j = 1; j < m; ++j) w[m+j] = u64(w[m+j-1])*step % p;
    }
    // Forward transform by decimation in frequency.
    for (int m = length/2; m; m /= 2) {
        for (int i = 0; i < length; i += 2*m) {
            for (int j = 0; j < m; ++j) {
                u32 a = x[i+j], b = x[i+m+j];
                x[i+j] = a+b >= p ? a+b-p : a+b;
                x[i+m+j] = u64(a+p-b)*w[m+j] % p;
            }
        }
    }
    // Pair frequencies k and -k. In bit-reversed order, this reverses
    // each block [m,2*m) for dyadic m. Negation preserves the least
    // significant set bit of k and complements all higher bits.
    x[0] = u64(x[0])*x[0] % p;
    x[1] = u64(x[1])*x[1] % p;
    for (int m = 2; m < length; m *= 2) {
        for (int j = 0; j < m/2; ++j) {
            u32 product = u64(x[m+j])*x[2*m-1-j] % p;
            x[m+j] = x[2*m-1-j] = product;
        }
    }
    // The product is even in k, so the inverse can use the same root
    // and a final division by length. Decimate in time to undo the order.
    for (int m = 1; m < length; m *= 2) {
        for (int i = 0; i < length; i += 2*m) {
            for (int j = 0; j < m; ++j) {
                u32 a = x[i+j], b = u64(x[i+m+j])*w[m+j] % p;
                x[i+j] = a+b >= p ? a+b-p : a+b;
                x[i+m+j] = a >= b ? a-b : a+p-b;
            }
        }
    }
    x.resize(h.size());
    u32 inv = power(length, p-2, p);
    for (u32 &v : x) v = u64(v)*inv % p;
    return x;
}

std::vector<u128> reconstruct(const Heights &h) {
    constexpr u32 p[] = {167772161, 469762049, 754974721, 1107296257, 1224736769};
    auto a = std::async(std::launch::async, autocorrelation<p[0],3>, std::cref(h));
    auto b = std::async(std::launch::async, autocorrelation<p[1],3>, std::cref(h));
    auto c = std::async(std::launch::async, autocorrelation<p[2],11>, std::cref(h));
    auto d = autocorrelation<p[3],5>(h);
    auto e = autocorrelation<p[4],3>(h);
    const Residues r[] = {a.get(), b.get(), c.get(), std::move(d), std::move(e)};

    // A(k) <= D sum_i H[i] = cap < 2^128. Never form the five-prime
    // product. Check each mixed-radix digit before multiplying.
    const u128 cap = u128(h.size()) * D / 2 * D;
    std::vector<u128> out(h.size());
    u128 m = 1;
    for (int j = 0; j < 5; ++j) {
        u32 q = p[j], inv = power(m % q, q-2, q);
        require(m % q != 0, "repeated modulus");
        for (int k = 0; k < int(h.size()); ++k) {
            u128 &v = out[k];
            u32 delta = r[j][k] + q - u32(v % q);
            u64 digit = u64(delta) * inv % q;
            require(digit <= (cap-v)/m, "autocorrelation exceeds mass bound");
            v += m*digit;
        }
        if (j == 4) require(m > cap/q, "insufficient CRT range");
        else m *= q;
    }
    return out;
}

u128 direct(const Heights &h, int k) {
    u128 s = 0;
    for (int i = std::max(0,-k); i < int(h.size()) - std::max(0,k); ++i)
        s += u128(h[i]) * (D - h[i+k]);
    return s;
}

struct Result {
    u128 peak = 0, second = 0;
    int lag = 0, runner = 0, count = 0, shifts = 0;
};

Result scan(const Heights &h, bool test) {
    const auto corr = reconstruct(h);
    const int n = int(h.size());
    Result ans;
    auto visit = [&](int lag, u128 mass, u128 product) {
        require(mass*D >= product, "negative overlap");
        u128 value = mass*D - product;
        if (test) require(value == direct(h, lag), "direct comparison failed");
        if (!ans.shifts || value > ans.peak) {
            ans.second = ans.peak;
            ans.runner = ans.lag;
            ans.peak = value;
            ans.lag = lag;
            ans.count = 1;
        } else {
            if (value == ans.peak) ++ans.count;
            if (ans.shifts == 1 || value > ans.second) {
                ans.second = value;
                ans.runner = lag;
            }
        }
        ++ans.shifts;
    };
    u128 prefix = u128(n)*D/2, suffix = prefix;
    visit(0, prefix, corr[0]);
    for (int k = 1; k < n; ++k) {
        prefix -= h[n-k];
        suffix -= h[k-1];
        visit(k, prefix, corr[k]);
        visit(-k, suffix, corr[k]);
    }
    require(ans.shifts == 2*n-1, "shift count");
    require(direct(h, ans.lag) == ans.peak, "wrong maximum");
    require(direct(h, ans.runner) == ans.second, "wrong runner-up");
    return ans;
}

int main(int argc, char **argv) try {
    require(argc == 4, "usage: ntt heights.bin peak lag");
    scan({0,D}, true);
    scan({D,0,1,D/2,D-1,D/2}, true);
    scan({D-39,22,8,D/2,17,D,D-8,D/2,D,0}, true);
    auto result = scan(read_heights(argv[1]), false);
    std::cout << "max=" << decimal(result.peak) << " lag=" << result.lag
              << " count=" << result.count << " runner_up=" << decimal(result.second)
              << " runner_lag=" << result.runner << " shifts=" << result.shifts
              << " direct=ok\n";
    require(result.count == 1, "maximum is not unique");
    require(decimal(result.peak) == argv[2], "unexpected peak");
    require(std::to_string(result.lag) == argv[3], "unexpected lag");
    return 0;
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
