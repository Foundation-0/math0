// Exploratory search only. No lower bound depends on this program.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Edge = std::pair<int,int>;
using Orbits = std::vector<std::vector<Edge>>;

static Word state;
static Word draw() {
    state ^= state << 7;
    state ^= state >> 9;
    return state;
}
static int choose(int n) { return (std::uint32_t(draw()) * Word(n)) >> 32; }
static int count(Word x) { return __builtin_popcountll(x); }
static int take(Word& x) {
    int i = __builtin_ctzll(x);
    x &= x-1;
    return i;
}
static Word one(int i) { return Word{1} << i; }

// Rotate every complete block by one. Any trailing vertices stay fixed.
static Orbits rotations(int n, int b) {
    int m = n/b*b;
    auto step = [=](int i) { return i < m ? i/b*b+(i+1)%b : i; };
    Orbits out;
    bool seen[64][64]{};
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
        if (seen[i][j]) continue;
        out.emplace_back();
        for (int u=i,v=j; !seen[u][v]; u=step(u),v=step(v)) {
            seen[u][v] = seen[v][u] = true;
            out.back().emplace_back(u,v);
        }
    }
    return out;
}

struct Board {
    Word adj[6][64]{};
    int edge[64][64]{};

    void set(int i, int j, int c) {
        int d = edge[i][j];
        adj[d][i] &= ~one(j);
        adj[d][j] &= ~one(i);
        edge[i][j] = edge[j][i] = c;
        adj[c][i] |= one(j);
        adj[c][j] |= one(i);
    }

    // Weighted copies using edge ij if it is assigned colour c.
    int cost(int i, int j, int c, char target) const {
        const Word* g = adj[c];
        Word x = g[i] & ~one(j), y = g[j] & ~one(i), z = x & y;
        int s = 0;
        if (target == '3') return 3*count(z);
        if (target == 's') {
            while (x) s += count(g[take(x)] & y);
        } else if (target == 'd') {
            int k = count(z);
            s = k*(k-1)/2;  // ij is the shared edge of two triangles
            while (z) {
                Word row = g[take(z)];
                s += count(row & x) + count(row & y);
            }
            return s;
        } else if (target == '4' || target == '5') {
            while (z) {
                int u = take(z);
                Word r = g[u] & z;
                if (target == '4') s += count(r);
                else while (r) {
                    int v = take(r);
                    s += count(g[v] & r);
                }
            }
        } else std::abort();
        return 2*s;
    }
};

struct Result {
    Board board{};
    int score = 1000000000;
};

static Result run(const std::string& t, const Orbits& orbits, int trials, int steps,
                  int seed, const Result* start = nullptr) {
    Result winner;
    state = 88272645463325252ULL + seed;
    int k = int(t.size());
    for (int trial=0; trial<trials; ++trial) {
        Result r;
        r.score = 0;
        if (start) r = *start;
        else for (const auto& o : orbits) {
            int c = choose(k);
            for (auto [x,y] : o) {
                r.score += r.board.cost(x,y,c,t[c]);
                r.board.set(x,y,c);
            }
        }
        Result best = r;
        double temp = start ? 0.58 : 2.6;
        double decay = std::exp(std::log(0.24/temp)/steps);
        int stale = 0;
        for (int it=0; it<steps && r.score; ++it, temp*=decay) {
            const auto& o = orbits[choose(int(orbits.size()))];
            auto [x,y] = o.front();
            int d = r.board.edge[x][y], c = (d+1+choose(k-1))%k;
            int delta = 0;
            for (auto [i,j] : o) {
                delta += r.board.cost(i,j,c,t[c]) - r.board.cost(i,j,d,t[d]);
                r.board.set(i,j,c);
            }
            if (delta > 0 && std::uint32_t(draw()) >=
                    4294967296.0*std::exp(-delta/(temp*o.size()))) {
                for (auto [i,j] : o) r.board.set(i,j,d);
            } else {
                r.score += delta;
                if (r.score < best.score) {
                    best = r;
                    stale = 0;
                }
            }
            if (++stale > steps/6) {
                r = best;
                stale = 0;
                temp *= 1.34;
            }
        }
        if (best.score < winner.score) winner = best;
    }
    return winner;
}

static void report(const std::string& t, int n) {
    auto singles = rotations(n,1);
    Result direct = run(t,singles,10,240000,231);
    Result blocks;
    int width = 0;
    for (int b=3; b<=n; ++b) {
        if (n%b > 1 || b == n-1) continue;
        auto candidate = run(t,rotations(n,b),5,100000/b,231);
        if (candidate.score < blocks.score) {
            blocks = candidate;
            width = b;
        }
    }
    auto warm = run(t,singles,5,160000,719,&blocks);
    int best = std::min(direct.score,warm.score);
    std::printf("%s %d %d %d %d %d\n",t.c_str(),n,direct.score,width,blocks.score,warm.score);
    std::fflush(stdout);
    if (best == 0) {
        const auto& board = direct.score == 0 ? direct.board : warm.board;
        for (int i=0; i<n; ++i) {
            for (int j=0; j<n; ++j)
                std::putchar(i==j ? 'x' : '0'+board.edge[i][j]);
            std::putchar('\n');
        }
    }
}

int main() {
    std::puts("targets order direct width block relaxed");
    report("sss4",37);
    report("sss3",24);
    report("ss33",30);
    report("ss4",20);
    report("s34",27);
    report("s4d",29);
    report("34d",31);
    report("4dd",35);
    report("ss43",49);
    report("s44",52);
    report("44d",55);
    report("3dd",21);
    report("s333",49);
    report("sssss",27);
    report("ssssss",34);
    report("335",45);
    report("344",55);
}
