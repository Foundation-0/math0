// Reconstruct a successful restart from a random stream and its search settings.
// The order code permutes the frames. No prefix or interior marks are supplied.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

namespace {
using Mask = __uint128_t;
using Word = uint64_t;
using Row = vector<int>;
constexpr int maxOptions = 2048;
constexpr int words = maxOptions / 64;
using Pool = array<Word,words>;

mt19937 engine;
int n, k, m, samples, prefix, capacity, exponent;
vector<Row> rows;
vector<bool> taken;

int pick(int total) { return (Word(engine()) * total) >> 32; }
Mask bit(int i) { return Mask(1) << i; }
int low(Mask s) {
    return Word(s) ? __builtin_ctzll(Word(s)) : 64 + __builtin_ctzll(Word(s >> 64));
}

// Assign two outer gaps and four offsets below the target scope to each ruler.
struct Frame { Mask mask; int a, b, c; };
vector<Frame> contain[90];
int budget;

bool cover(Mask unused, int i) {
    if (!unused) return true;
    if (--budget <= 0) return false;
    int col = -1, fewest = numeric_limits<int>::max();
    for (Mask s = unused; s; s &= s - 1) {
        int d = low(s), count = 0;
        for (const auto &v : contain[d])
            if (!(v.mask & ~unused) && ++count >= fewest) break;
        if (!count) return false;
        if (count < fewest) { fewest = count; col = d; }
    }
    const auto &options = contain[col];
    size_t first = pick(options.size());
    for (size_t j = 0; j < options.size() && budget > 0; ++j) {
        const auto &v = options[(first + j) % options.size()];
        if (v.mask & ~unused) continue;
        if (cover(unused ^ v.mask, i+1)) {
            rows[i] = {0, v.a, m-v.c-v.b, m-v.c};
            return true;
        }
    }
    return false;
}

void frames() {
    rows.resize(n);
    for (int a=1; a<=2*n; ++a)
        for (int b=a+1; b<=2*n; ++b)
            for (int c=0; c+a+b<4*n; ++c) {
                Mask used = bit(c) | bit(c+a) | bit(c+b) | bit(c+a+b)
                          | bit(4*n+a-1) | bit(4*n+b-1);
                for (Mask s=used; s; s &= s-1)
                    contain[low(s)].push_back({used,a,b,c});
            }
    do { budget = 2500; } while (!cover(bit(6*n)-1,0));
    taken.assign(m+1,true);
    for (int d=2*n+1; d<=m-4*n; ++d) taken[d] = false;
}

// Some positions are midpoints of two marks. The sampler counts them before
// drawing and rejects them afterwards. The enumeration filters them first.
bool midpoint(const Row &r, int x) {
    for (size_t i=0; i<r.size(); ++i)
        for (size_t j=0; j<i; ++j)
            if (r[i]+r[j] == 2*x) return true;
    return false;
}
Row options(const Row &r, bool increasing) {
    Row out;
    int lo = increasing && r.size()>4 ? r.back()+1 : 0;
    for (int x=lo; x<=m-4*n; ++x) {
        bool good = true;
        for (int y:r) if (taken[abs(x-y)]) { good = false; break; }
        if (good && (!increasing || !midpoint(r,x))) out.push_back(x);
    }
    return out;
}
void add(Row &r, int x) {
    for (int y:r) taken[abs(x-y)] = true;
    r.push_back(x);
}
void undo(Row &r) {
    int x = r.back();
    r.pop_back();
    for (int y:r) taken[abs(x-y)] = false;
}

double high;
Row winner;
void evaluate(int i) {
    int least = 1000;
    double score = 1;
    for (int j=i+1; j<n; ++j) {
        int c = options(rows[j],false).size();
        if (c < k-3) return;
        least = min(least,c);
        score *= c;
    }
    score *= least;
    const auto &r = rows[i];
    auto bounds = minmax_element(r.begin()+4,r.end());
    for (int h=0; h<exponent; ++h)
        score *= 1 + double(*bounds.second - *bounds.first)/m;
    if (score > high) { high = score; winner = r; }
}

struct Group {
    vector<Row> choices;
    vector<Row> distances;
    vector<Pool> conflict;
    Pool full{};
    void save(const Row &r) {
        int t = choices.size();
        choices.push_back(r);
        Row d;
        full[t/64] |= Word(1) << (t%64);
        for (size_t i=4; i<r.size(); ++i)
            for (size_t j=0; j<i; ++j) {
                int x = abs(r[i]-r[j]);
                d.push_back(x);
                conflict[x][t/64] |= Word(1) << (t%64);
            }
        distances.push_back(d);
    }
};
vector<Group> groups;
int remaining;
void enumerate(int i) {
    Row &r = rows[i];
    int need = k+1-int(r.size());
    Row moves = options(r,true);
    int count = int(moves.size())-need+1;
    if (need>1 && i<prefix) count = min(count,max(1,2*int(moves.size())/need));
    while (count>0 && remaining>0) {
        int a = pick(count);
        int x = moves[a];
        moves[a] = moves[--count];
        add(r,x);
        if (need>1) enumerate(i);
        else {
            if (i<prefix) evaluate(i);
            else groups[i].save(r);
            --remaining;
        }
        undo(r);
    }
}

void fixedRows() {
    for (int i=0; i<prefix; ++i) {
        int p = i, least = 10000;
        for (int j=i; j<n; ++j) {
            int score = int(options(rows[j],false).size()) + pick(5);
            if (score < least) { p = j; least = score; }
        }
        swap(rows[p],rows[i]);
        Row &r = rows[i];
        high = 0;
        if (least <= 45) { remaining = samples; enumerate(i); }
        else for (int s=0; s<samples; ++s) {
            while (int(r.size()) <= k) {
                Row moves = options(r,false);
                if (moves.empty()) break;
                int x = moves[pick(moves.size())];
                if (midpoint(r,x)) break;
                add(r,x);
            }
            if (int(r.size()) == k+1) evaluate(i);
            while (r.size()>4) undo(r);
        }
        if (!high) throw runtime_error("no legal prefix");
        for (int h=4; h<=k; ++h) add(r,winner[h]);
    }
}

// Branch on the smallest remaining list and remove every intersecting choice.
bool match(unsigned mask, const Pool *available) {
    if (!mask) return true;
    int best = -1, least = capacity+1;
    for (unsigned s=mask; s; s&=s-1) {
        int j=__builtin_ctz(s), count=0;
        for (int t=0; t<capacity/64; ++t) count+=__builtin_popcountll(available[j][t]);
        if (count<least) { best=j; least=count; }
    }
    unsigned rest = mask ^ (1u<<best);
    Pool next[15];
    for (int w=0; w<capacity/64; ++w)
        for (Word v=available[best][w]; v; v&=v-1) {
            int index=64*w+__builtin_ctzll(v);
            bool ok=true;
            for (unsigned s=rest; s; s&=s-1) {
                int j=__builtin_ctz(s);
                next[j]=available[j];
                for (int d:groups[best].distances[index]) {
                    const auto &bad=groups[j].conflict[d];
                    for (int t=0; t<capacity/64; ++t) next[j][t] &= ~bad[t];
                }
                Word any=0;
                for (int t=0; t<capacity/64; ++t) any |= next[j][t];
                if (!any) { ok=false; break; }
            }
            if (ok && match(rest,next)) {
                rows[best]=groups[best].choices[index];
                return true;
            }
        }
    return false;
}
}

int main() try {
    unsigned seed, restart;
    int tail;
    Word before, offset;
    string order;
    if (!(cin>>n>>k>>m>>seed>>restart>>samples>>tail>>before>>offset>>order>>capacity>>exponent)
        || n<6 || n>15 || k<6 || k>7 || m<20*n || m>550 || tail<=0 || tail>=n
        || (capacity!=512 && capacity!=1024 && capacity!=2048) || samples<1
        || samples>512 || exponent<0 || exponent>4 || before>offset || offset>3000000000ULL)
        throw runtime_error("invalid restart settings");
    prefix=n-tail;
    engine.seed(seed);
    engine.discard(before);
    frames();
    if (order=="shuffle") {
        engine.seed(seed*100000u+restart);
        for (int j=1; j<n; ++j) swap(rows[j],rows[pick(j+1)]);
    } else {
        auto initial=rows;
        string ranks;
        if (int(order.size())!=n) throw runtime_error("order length");
        for (int i=0; i<n; ++i) {
            int index=order[i]-'a';
            if (index<0 || index>=n || ranks.find(order[i])!=string::npos)
                throw runtime_error("frame order");
            ranks.push_back(order[i]);
            rows[i]=initial[index];
        }
        engine.seed(seed);
        engine.discard(offset);
    }
    groups.resize(n);
    fixedRows();
    Pool pool[15]{};
    for (int i=prefix; i<n; ++i) {
        groups[i].conflict.resize(m+1);
        remaining=capacity;
        enumerate(i);
        pool[i]=groups[i].full;
    }
    if (!match((1u<<n)-(1u<<prefix),pool)) throw runtime_error("incompatible lists");
    for (auto &r:rows) {
        sort(r.begin(),r.end());
        for (int j=0; j<=k; ++j) cout<<r[j]<<(j==k?'\n':' ');
    }
} catch (const exception &e) {
    cerr<<e.what()<<'\n';
    return 1;
}
