// Integer-only generator. See PRIMES.md for error and size estimates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using i128 = __int128_t;
using u128 = __uint128_t;
using i64 = std::int64_t;
using u64 = std::uint64_t;
using Limbs = std::array<u64, 4>;
constexpr int limit = 100000000, end_check = 100000007, block = 1 << 16;
constexpr i128 unit = i128(1) << 62;
constexpr i64 log_width = 4096, norm = 1000000000, decimal = 1000000;

void require(bool ok) {
    if (!ok) throw std::runtime_error("arithmetic limit or unresolved comparison");
}

u64 log_part(int n, int d) {
    const u64 y = unit * (n - d) / (n + d);
    const u64 z = u128(y) * y >> 62;
    u64 power = y, sum = 0;
    for (unsigned j = 1; j < 44; j += 2) {
        sum += power / j;
        power = u128(power) * z >> 62;
    }
    return 2 * sum;
}

i128 log_lower(int p) {
    static const i128 log2 = log_part(2, 1);
    const int k = 31 - __builtin_clz(unsigned(p));
    return log2 * k + log_part(p, 1 << k);
}

// Big-endian words of a^2 b.
Limbs square_scaled(i128 a, int b) {
    u128 t = a < 0 ? -a : a;
    const u128 low = u64(t), high = t >> 64;
    const u128 r0 = low * low, cross = high * low;
    const u128 r1 = (r0 >> 64) + 2 * u128(u64(cross));
    const u128 r2 = high * high + 2 * (cross >> 64) + (r1 >> 64);
    Limbs result{u64(r2 >> 64), u64(r2), u64(r1), u64(r0)};
    u128 carry = 0;
    for (int i = 3; i >= 0; --i) {
        carry += u128(result[i]) * b;
        result[i] = u64(carry);
        carry >>= 64;
    }
    require(carry == 0);
    return result;
}

// Sign of a / sqrt(x) - b / sqrt(y).
int compare(i128 a, int x, i128 b, int y) {
    if ((a < 0) != (b < 0)) return a < 0 ? -1 : 1;
    auto lhs = square_scaled(a, y), rhs = square_scaled(b, x);
    return (a < 0 ? -1 : 1) * ((lhs > rhs) - (lhs < rhs));
}

i64 floor_normalized(i128 a, int x) {
    i64 l = -10 * norm, r = 10 * norm;
    require(compare(a * norm, x, unit * l, 1) >= 0);
    require(compare(a * norm, x, unit * r, 1) < 0);
    while (r - l > 1) {
        const i64 mid = l + (r - l) / 2;
        if (compare(a * norm, x, unit * mid, 1) < 0) r = mid;
        else l = mid;
    }
    return l;
}

struct Interval {
    i128 lo = 0, hi = 0;
    void add(i128 v) {
        lo += v;
        hi += v + log_width;
    }
    void write() const {
        const i64 l = lo * decimal / unit, h = (hi * decimal + unit - 1) / unit;
        require(0 <= h - l && h - l <= 1);
        std::cout << '[' << l << ',' << h << ']';
    }
};

struct Extreme {
    int x = 0;
    i128 low = 0, high = 0;
    // Maximize sign times the score.
    void offer(int n, const Interval& sum, int sign) {
        if (x == n) return;
        const i128 a = sign * ((sign > 0 ? sum.lo : sum.hi) - unit * n);
        const i128 b = sign * ((sign > 0 ? sum.hi : sum.lo) - unit * n);
        if (x == 0 || compare(a, n, high, x) > 0) {
            x = n;
            low = a;
            high = b;
        } else {
            require(compare(b, n, low, x) < 0);
        }
    }
    i64 write(int sign) const {
        const i64 l = floor_normalized(sign > 0 ? low : -high, x);
        const i64 h = -floor_normalized(sign > 0 ? -high : low, x);
        require(0 <= h - l && h - l <= 1);
        std::cout << '[' << x << ',' << l << ',' << h << ']';
        return std::max(-l, h);
    }
};

struct MobiusExtreme {
    i64 x = 0, m = 0;
    void offer(i64 n, i64 value, int sign) {
        if (x == 0 || i128(sign) * value * value * x > i128(sign) * m * m * n) {
            x = n;
            m = value;
        }
    }
    void write() const { std::cout << '[' << x << ',' << m << ']'; }
};

i64 ceil_div(i128 a, i128 b) { return (a + b - 1) / b; }

// Upper bound for exp(sqrt(j log(10) / R)) in millionths, j >= 1.
// For j = 0 bound exp(1/(2R)) instead.
i64 exp_factor(int j) {
    const i64 r = 5558691;
    i64 z = 0;
    if (j == 0) z = ceil_div(decimal * decimal, 2 * r);
    else {
        while (i128(z) * z * r < i128(j) * 2302586 * decimal * decimal) ++z;
    }
    require(z < 2 * decimal);
    constexpr i64 prec = 1000000000000000;
    i64 term = prec, result = prec;
    for (int k = 1; k <= 24; ++k) {
        term = ceil_div(i128(term) * z, k * decimal);
        result += term;
    }
    return ceil_div(i128(result + 1) * decimal, prec);
}

i64 envelope(i64 amplitude, i64 factor, int lower) {
    const i128 a = i128(amplitude) * factor;
    i64 l = 0, r = 3 * decimal;
    auto enough = [=](i64 y) { return i128(y) * y * norm * norm * lower >= a * a; };
    require(enough(r));
    while (l < r) {
        const i64 mid = (l + r) / 2;
        if (enough(mid)) r = mid;
        else l = mid + 1;
    }
    return r;
}

struct Row {
    int pi = 0, m = 0, p = 0, q = 0;
    Interval theta, psi, window;
    Extreme theta_min, theta_max, psi_min, psi_max;
    MobiusExtreme m_min, m_max;
    void gap(int first, int last) {
        if (last - first > q - p) { p = first; q = last; }
    }
    void write(int j, int b) const {
        std::cout << "    {\"end\":" << b << ",\"pi\":" << pi << ",\"M\":" << m
                  << ",\"gap\":[" << p << ',' << q << "],\"theta\":";
        theta.write();
        std::cout << ",\"psi\":";
        psi.write();
        std::cout << ",\"window\":";
        window.write();
        std::cout << ",\"theta_min\":";
        theta_min.write(-1);
        std::cout << ",\"theta_max\":";
        theta_max.write(1);
        std::cout << ",\"psi_min\":";
        const i64 mn = psi_min.write(-1);
        std::cout << ",\"psi_max\":";
        const i64 mx = psi_max.write(1);
        std::cout << ",\"M_abs_min\":";
        m_min.write();
        std::cout << ",\"M_abs_max\":";
        m_max.write();
        const i64 e = exp_factor(j);
        std::cout << ",\"exp_upper\":" << e
                  << ",\"C_upper\":" << envelope(std::max(mn, mx), e, b / 10) << '}';
    }
};
} // namespace

int main() {
    std::vector<int> primes;
    std::vector<std::pair<int, int>> powers;
    for (int p = 2; p * p <= end_check; ++p) {
        bool prime = true;
        for (int q : primes) {
            if (q * q > p) break;
            if (p % q == 0) { prime = false; break; }
        }
        if (!prime) continue;
        primes.push_back(p);
        for (i64 y = p * p; y <= limit; y *= p) powers.emplace_back(y, p);
    }
    std::sort(powers.begin(), powers.end());
    powers.emplace_back(limit + 1, 0);
    std::size_t power_index = 0;
    std::array<Row, 8> rows{};
    std::array<int, block> product;
    std::array<std::int8_t, block> mu;
    Interval theta, psi;
    int bin = 0, a = 1, b = 10, count = 0, mertens = 0, prev = 0, prev_bin = 0;
    for (int start = 1; start <= end_check; start += block) {
        const int stop = std::min(end_check + 1, start + block);
        product.fill(1);
        mu.fill(1);
        for (int p : primes) {
            if (p * p >= stop) break;
            // Skip p itself. This leaves product = 1 for primes.
            for (int k = (p - start % p) % p; k < stop - start; k += p) {
                if (start + k == p) continue;
                product[k] *= p;
                mu[k] = -mu[k];
            }
            const int square = p * p;
            for (int k = (square - start % square) % square; k < stop - start; k += square)
                mu[k] = 0;
        }
        for (int n = start; n < stop; ++n) {
            const int k = n - start;
            const bool prime = n > 1 && product[k] == 1;
            if (prime) {
                if (prev) {
                    require(prev_bin < 8);
                    rows[prev_bin].gap(prev, n);
                }
                prev_bin = bin;
                prev = n;
            }
            if (n > limit) continue;
            Row& row = rows[bin];
            mertens += product[k] == n ? mu[k] : -mu[k];
            row.m_min.offer(n, mertens, -1);
            row.m_max.offer(n, mertens, 1);
            const bool power = powers[power_index].first == n;
            if (power || prime) {
                if (n > a) row.psi_min.offer(n - 1, psi, -1);
                const i128 log = log_lower(prime ? n : powers[power_index++].second);
                psi.add(log);
                if (n > b - b / 10) row.window.add(log);
                if (prime) {
                    ++count;
                    if (n > a) row.theta_min.offer(n - 1, theta, -1);
                    theta.add(log);
                }
            }
            if (prime || n == a) row.theta_max.offer(n, theta, 1);
            if (power || prime || n == a) row.psi_max.offer(n, psi, 1);
            if (n == b) {
                row.theta_min.offer(n, theta, -1);
                row.psi_min.offer(n, psi, -1);
                row.theta = theta;
                row.psi = psi;
                row.m = mertens;
                row.pi = count;
                ++bin;
                a = b + 1;
                b *= 10;
            }
        }
    }
    require(prev == end_check && bin == 8);
    std::cout << "{\n  \"limit\":" << limit << ",\"next\":" << prev
              << ",\"norm_scale\":" << norm << ",\"value_scale\":" << decimal
              << ",\"R\":[5558691,1000000],\n  \"bins\":[\n";
    b = 10;
    for (int j = 0; j < 8; ++j, b *= 10) {
        rows[j].write(j, b);
        std::cout << (j == 7 ? "\n" : ",\n");
    }
    std::cout << "  ]\n}\n";
}
