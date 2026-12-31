// Single-threaded exact, incremental memetic tabu search for aperiodic LABS.
// Reads the CSV on standard input. Output includes all final best bitstrings.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int M = 144, INF = 100000000, POP = 24;
using Bits = std::array<int16_t, M>;

struct Random {
    uint64_t s;
    int pick(int m) {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        return int(s % m);
    }
};

struct Entry {
    int e = INF;
    Bits x{};
    std::string str(int n) const {
        std::string r;
        for (int i = 0; i < n; ++i)
            r += x[i] > 0 ? '1' : '0';
        return r;
    }
};

int recompute(const Bits& x, int n, int16_t *corr = nullptr) {
    int e = 0;
    for (int k = 1; k < n; ++k) {
        int c = 0;
        for (int i = 0; i < n-k; ++i) c += x[i] * x[i+k];
        if (corr) corr[k] = c;
        e += c*c;
    }
    return e;
}

template<bool Skew>
struct State {
    // Reverse copy y allows linear loads for the terms x[i-k].
    int16_t f[3*M]{}, r[3*M]{}, c[M]{};
    int n;
    int16_t *x = f + M;
    int16_t *y = r + M;

    explicit State(int length) : n(length) {}
    void init(const Bits& v) {
        for (int i = 0; i < n; ++i) y[n-1-i] = x[i] = v[i];
        recompute(v, n, c);
    }
    // Skew: odd lags vanish. At even lags the mirrored site gives the
    // same change, except that the mutual product must stay unchanged.
    template<bool commit>
    int evaluate(int i) {
        int e = 0;
        const int j = n-1-i, factor = (Skew ? 4 : 2)*x[i];
        for (int k = (Skew ? 2 : 1); k < M; k += (Skew ? 2 : 1)) {
            const int16_t v = c[k] - factor * (x[i+k]+y[j+k]);
            if (commit) c[k] = v;
            else e += v*v;
        }
        if (Skew) {
            const int k = j-i;
            const int d = factor * x[j];
            if (commit) c[k] += d;
            else e += d * (2*(c[k]-factor*(x[i+k]+y[j+k]))+d);
        }
        if (commit) {
            y[j] = x[i] = -x[i];
            if (Skew) y[i] = x[j] = -x[j];
        }
        return e;
    }
    void save(Entry& best, int e) const {
        std::copy_n(x, n, best.x.begin());
        best.e = e;
    }
};

template<bool Skew>
void run(int n, int rounds, int steps, const Entry& reference) {
    Random rng{uint64_t(n)*0x9e3779b97f4a7c15ULL + Skew};
    State<Skew> z(n);
    int m = Skew ? n/2 : n;
    std::array<Entry, POP> pool;
    Entry best;
    Entry blind;
    uint64_t tested = 0;
    for (int round = 0; round < rounds; ++round) {
        // First half is independent. Second half also explores variants
        // of the published sequence (projected onto skew when required).
        Entry local;
        if (round < POP || round%7 == 0) {
            for (int i = 0; i < m; ++i) local.x[i] = rng.pick(2)*2-1;
        } else if (round >= rounds/2 && round%4 == 0) {
            local.x = reference.x;
            if (Skew && local.x[m] < 0)
                for (int i = 0; i < m; ++i) local.x[i] = -local.x[i];
            int flips = 2 + rng.pick(m/5);
            while (flips--) local.x[rng.pick(m)] *= -1;
        } else {
            auto choose = [&]() {
                const int a = rng.pick(POP), b = rng.pick(POP);
                return pool[a].e < pool[b].e ? a : b;
            };
            const auto& p = pool[choose()].x;
            const auto& q = pool[choose()].x;
            const int cut = rng.pick(m), sign = 2*rng.pick(2)-1;
            bool uniform = rng.pick(2);
            for (int i = 0; i < m; ++i)
                local.x[i] = (uniform ? rng.pick(2) : i < cut) ? p[i] : sign*q[i];
            int flips = 1 + rng.pick(m/10);
            while (flips--) local.x[rng.pick(m)] *= -1;
        }
        if (Skew) {
            local.x[m] = 1;
            for (int i = 0; i < m; ++i)
                local.x[n-1-i] = ((m-i)%2 ? -1 : 1)*local.x[i];
        }
        z.init(local.x);
        local.e = recompute(local.x, n);
        int tabu[M]{};
        for (int t = 0; t < steps; ++t) {
            int best_move = -1, e = INF, ties = 0;
            for (int i = 0; i < m; ++i) {
                int next = z.template evaluate<false>(i);
                if ((tabu[i] > t && next >= local.e) || next > e) continue;
                if (next < e) ties = 0;
                if (rng.pick(++ties) == 0) {
                    best_move = i;
                    e = next;
                }
            }
            tested += m;
            if (best_move < 0) throw std::runtime_error("all moves tabu");
            z.template evaluate<true>(best_move);
            tabu[best_move] = t + 2 + m/18 + rng.pick(m/12 + 2);
            if (e < local.e) z.save(local, e);
        }
        if (recompute(local.x, n) != local.e)
            throw std::runtime_error("incremental score drift");
        if (local.e < best.e) best = local;
        if (round+1 == rounds/2) blind = best;
        bool duplicate = false;
        int worst = 0;
        for (int j = 0; j < POP; ++j) {
            if (pool[j].x == local.x) duplicate = true;
            if (pool[j].e > pool[worst].e) worst = j;
        }
        if (!duplicate && (pool[worst].e >= local.e || rng.pick(8) == 0))
            pool[worst] = local;
    }
    std::cout << n << ',' << (Skew ? "skew" : "general") << ',' << tested
              << ',' << blind.e << ',' << best.e << ',' << reference.e << ','
              << best.str(n) << ',' << blind.str(n) << std::endl;
}

int main(int argc, char** argv) {
    const int rounds = argc > 1 ? std::stoi(argv[1]) : 1024;
    const int steps = argc > 2 ? std::stoi(argv[2]) : 512;
    if (rounds < 2*POP || steps < 1 || steps > 1000000)
        throw std::runtime_error("bad budget");
    std::string line;
    std::getline(std::cin, line);
    std::cout << "n,mode,neighbors,blind_energy,best_energy,benchmark,bits,blind_bits\n";
    while (std::getline(std::cin, line)) {
        std::replace(line.begin(), line.end(), ',', ' ');
        std::istringstream ss(line);
        std::string source,bits;
        int n;
        Entry ref;
        if (!(ss >> n >> ref.e >> source >> bits) || n < 67 || n > 130 ||
            n != int(bits.size()) || bits.find_first_not_of("01") != std::string::npos)
            throw std::runtime_error("invalid row");
        for (int i = 0; i < n; ++i) ref.x[i] = bits[i]=='1' ? 1 : -1;
        if (recompute(ref.x,n) != ref.e) throw std::runtime_error("reference mismatch");
        run<false>(n,rounds,steps,ref);
        if (n%2) run<true>(n,rounds,steps,ref);
    }
}
