// Differential test for the distance search. Only the matrix generator and
// tested implementation come from distance.cpp. The oracle treats their rows
// as plain binary matrices and never uses the search's packing or symmetry.
#define CUSTOM_SOLVER
#include "distance.cpp"

namespace oracle {
using Word = unsigned __int128;
using Syndrome = uint64_t;
using Pack = uint32_t;

void require(bool ok, const char* reason) {
    if (!ok) throw runtime_error(reason);
}

Word bit(int i) { return Word(1) << i; }
int weight(Word v) {
    return __builtin_popcountll(uint64_t(v)) + __builtin_popcountll(uint64_t(v >> 64));
}

struct Linear {
    array<Syndrome, 128> columns{};
    array<Word, 128> rows{};
    int dimension = 0;

    Word reduce(Word v) const {
        for (int i = n-1; i >= 0; --i)
            if ((v & bit(i)) && rows[i]) v ^= rows[i];
        return v;
    }
    Syndrome boundary(Word v) const {
        Syndrome s = 0;
        for (int i = 0; i < n; ++i) if (v & bit(i)) s ^= columns[i];
        return s;
    }
    bool logical(Word v) const { return boundary(v) == 0 && reduce(v) != 0; }

    Linear() {
        require(n <= 128 && m <= 64, "oracle dimensions");
        for (int i = 0; i < m; ++i)
            for (int q : X[i]) columns[q] ^= Syndrome(1) << i;
        for (const auto& row : Z) {
            Word v = 0;
            for (int q : row) v ^= bit(q);
            require(weight(v) == w && boundary(v) == 0, "invalid stabilizer");
            v = reduce(v);
            if (v) {
                int i = n-1;
                while (!(v & bit(i))) --i;
                rows[i] = v;
                ++dimension;
            }
        }
    }
};

// Pack four increasing 1-based indices into a word. Any support of weight
// d has a unique split into its first floor(d/2) and last ceil(d/2) indices.
// The whole syndrome vanishes iff the two half syndromes are identical.
struct Half {
    Syndrome syndrome;
    Pack indices;
    int count() const {
        return indices == 0 ? 0 : (39-__builtin_clz(indices))/8;
    }
    int first() const { return indices ? int(indices >> (8*(count()-1))) : 0; }
    int last() const { return indices & 255; }
    Word unpack() const {
        Word u = 0;
        for (Pack x = indices; x; x >>= 8) u |= bit((x & 255)-1);
        return u;
    }
};

void subsets(vector<Half>& all, const Linear& a, Half h, int left) {
    all.push_back(h);
    if (!left) return;
    for (int j = h.last(); j < n; ++j)
        subsets(all, a, {h.syndrome ^ a.columns[j], (h.indices << 8) | Pack(j+1)}, left-1);
}

struct Counts {
    uint64_t halves = 0, cycles = 0, stabilizers = 0, minima = 0;
    int distance = 0;
};

Counts exhaustive(const Linear& a, int cutoff) {
    require(cutoff > 0 && cutoff <= 8, "weight limit");
    int limit = (cutoff+1)/2;
    uint64_t total = 1, term = 1;
    for (int i = 1; i <= limit; ++i) {
        term = term*(n-i+1)/i;
        total += term;
    }
    vector<Half> all;
    all.reserve(total);
    subsets(all, a, {0, 0}, limit);
    require(all.size() == total, "subset count");
    sort(all.begin(), all.end(), [](Half x, Half y){ return x.syndrome < y.syndrome; });
    Counts out{total, 0, 0, 0, cutoff+1};
    for (size_t begin = 0, end; begin < all.size(); begin = end) {
        end = begin+1;
        while (end < all.size() && all[begin].syndrome == all[end].syndrome) ++end;
        if (end == begin+1) continue;
        for (size_t i = begin; i < end; ++i) for (size_t j = begin; j < end; ++j) {
            const Half x = all[i], y = all[j];
            if (x.last() >= y.first()) continue;
            int d = x.count() + y.count();
            if (d > cutoff || x.count() != d/2) continue;
            Word v = x.unpack() | y.unpack();
            require(weight(v) == d && a.boundary(v) == 0, "invalid split");
            ++out.cycles;
            if (!a.reduce(v)) { ++out.stabilizers; continue; }
            if (d < out.distance) { out.distance = d; out.minima = 0; }
            if (d == out.distance) ++out.minima;
        }
    }
    require(out.minima > 0, "oracle cutoff too small");
    return out;
}

// Square torus. X stars and Z plaquettes give distance L in either direction.
void torus(int L) {
    p = L; n = 2*L*L; m = L*L; w = 4; X.clear(); Z.clear();
    auto edge = [=](int i, int j, int dir) {
        return (dir*L+(i+L)%L)*L+(j+L)%L;
    };
    for (int i = 0; i < L; ++i) for (int j = 0; j < L; ++j) {
        X.push_back({edge(i,j,0),edge(i,j,1),edge(i,j-1,0),edge(i-1,j,1)});
        Z.push_back({edge(i,j,0),edge(i,j,1),edge(i+1,j,0),edge(i,j+1,1)});
    }
}

int runs = 0, rejections = 0;
uint64_t nodes = 0;

void differential(int d) {
    Linear linear;
    check();
    require(linear.dimension == basis.rank, "rank mismatch");
    for (int bound : {d-1,d}) {
        auto tested = make_unique<Solver>();
        bool found = tested->run(bound, 0, n/p);
        ++runs;
        nodes += tested->nodes;
        require(found == (bound == d), "decision mismatch");
        if (found) {
            Word v = 0;
            for (int q = 0; q < n; ++q) if (tested->answer[q]) v |= bit(q);
            require(weight(v) == d && tested->best == d && linear.logical(v), "witness mismatch");
            require(!linear.logical(v ^ 1), "single-bit mutation accepted");
            Word stab = 0;
            for (int q : Z.front()) stab |= bit(q);
            require(!linear.logical(stab), "stabilizer accepted");
            rejections += 2;
        }
    }
}

void trial(int cutoff) {
    Counts result = exhaustive(Linear(), cutoff);
    int d = result.distance;
    require(d == cutoff, "wrong expected distance");
    if (w == 4) require(result.minima == uint64_t(2*p), "torus degeneracy");
    cout << w << ',' << p << ',' << n << ',' << result.halves << ','
         << result.cycles << ',' << result.stabilizers << ',' << d << ',' << result.minima << '\n';
    int period = p;
    // Each tested code has a duality exchanging X and Z. Relabel qubits
    // and change check order to vary pivots, first branches and tie pruning.
    mt19937 random(20261227u + n);
    for (int side = 0; side < 2; ++side) {
        H oldX = X, oldZ = Z;
        p = period;
        differential(d);
        p = 1;
        differential(d);
        for (int trial = 0; trial < 4; ++trial) {
            vector<int> perm(n);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), random);
            for (auto mat : {&X,&Z}) {
                for (auto& row : *mat) for (int& q : row) q = perm[q];
                shuffle(mat->begin(), mat->end(), random);
            }
            differential(d);
        }
        X = oldZ; Z = oldX;
    }
    p = period;
}
} // namespace oracle

int main() try {
    cout << "w,p,n,half_subsets,nonempty_cycles,stabilizers,d,minimum_logicals\n";
    for (int L = 3; L <= 6; ++L) { oracle::torus(L); oracle::trial(L); }
    w = 6;
    p = 5; build(1,4,2,4); oracle::trial(6);
    p = 6; build(4,2,5,4); oracle::trial(7);
    p = 7; build(5,3,5,3); oracle::trial(8);
    w = 8;
    p = 12; build(3,4,11,2,6,8); oracle::trial(4);
    p = 13; build(6,9,2,12,4,5); oracle::trial(6);
    p = 14; build(3,5,12,10,13,9); oracle::trial(8);
    p = 15; build(8,6,13,12,9,3); oracle::trial(6);
    p = 16; build(4,2,14,13,8,5); oracle::trial(4);
    cerr << "decisions=" << oracle::runs << " tamper_rejections=" << oracle::rejections
         << " nodes=" << oracle::nodes << '\n';
}
 catch (const runtime_error& e) {
    cerr << "oracle rejected: " << e.what() << "\n";
    return 2;
}
