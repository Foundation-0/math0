// Minimum-flattening-rank lifting obstruction mu_i(D) over F2.
//
// D = sum_r u_r (x) v_r (x) w_r  binary, F = integer evaluation, T = <m,k,n> matmul tensor.
// b = (F - T)/2 mod 2,  J = first-order Jacobian over F2 (columns e_i(x)v_r(x)w_r, ...).
// Coset  C(D) = b + im J.   mu_i(D) = min { rank flatten_i(E) : E in C(D) }.
// Exact duality used here: let Lambda = basis of ker J^T (left kernel), syndrome
//   s(x) = (<lambda_j, x>)_j.  E in C(D)  <=>  s(E) = s(b) =: sigma.
// A subspace P <= F2^{d_i} of column spaces admits E in C(D) with col space in P iff
//   sigma in span{ s(p (x) e_m) : p in P, m in rest }.
// mu_i >= 2  <=>  no nonzero p is feasible (exhaustive over 2^{d_i}-1 vectors, Gray code).
// For every excluded p a dual certificate c with c.s(p(x)e_m)=0 for all m and c.sigma=1
// exists; optionally the corresponding tensor lambda = sum_j c_j lambda_j is printed so an
// independent checker can confirm  J^T lambda = 0,  <lambda,b> = 1,  p^T flatten_i(lambda) = 0.
//
// usage: mu <file.fac> <mode:0|1|2|3> [certfile] [threads]
//   mode 0: only Jacobian data;  mode i: exhaustive exclusion for flattening i.
// Also: mu <file.fac> ub <mode> <maxdim> <random_trials> <seed>  -> upper-bound search,
//   prints the first feasible subspace found and E (hex) for independent checking.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

int M_, K_, N_, R;          // matrix dims m,k,n and rank
int A, B, Cc, NT;           // tensor dims a,b,c and NT = a*b*c
vector<vector<int>> U, V, Wv;
vector<int> T, F;
vector<u64> bvec;           // b as NT-bit vector
int NW;                     // words for NT bits
int K, KW;                  // kernel dim and words
vector<vector<u64>> S;      // S[x] syndrome of e_x, K bits
vector<u64> sigma;
vector<int> freecols;       // free columns f_j defining lambda_j

static inline int idx(int i, int j, int k) { return static_cast<int>((static_cast<std::size_t>(i) * static_cast<std::size_t>(B) + static_cast<std::size_t>(j)) * static_cast<std::size_t>(Cc) + static_cast<std::size_t>(k)); }
static inline void setb(vector<u64>& v, int x) { v[x >> 6] |= 1ULL << (x & 63); }
static inline int getb(const vector<u64>& v, int x) { return (v[x >> 6] >> (x & 63)) & 1; }

void load(const char* path) {
    FILE* f = fopen(path, "r");
    int sym, kind, den;
    if (fscanf(f, "%d %d %d %d %d %d %d", &M_, &K_, &N_, &sym, &kind, &R, &den) != 7) exit(3);
    if (sym != 0) { fprintf(stderr, "sym unsupported\n"); exit(3); }
    A = static_cast<int>(static_cast<std::size_t>(M_) * static_cast<std::size_t>(K_)); B = static_cast<int>(static_cast<std::size_t>(K_) * static_cast<std::size_t>(N_)); Cc = static_cast<int>(static_cast<std::size_t>(M_) * static_cast<std::size_t>(N_)); NT = static_cast<int>(static_cast<std::size_t>(A) * static_cast<std::size_t>(B) * static_cast<std::size_t>(Cc));
    U.assign(R, vector<int>(A)); V.assign(R, vector<int>(B)); Wv.assign(R, vector<int>(Cc));
    for (int r = 0; r < R; r++) {
        for (auto& x : U[r]) { if (fscanf(f, "%d", &x) != 1) exit(3); x = ((x % 2) + 2) % 2; }
        for (auto& x : V[r]) { if (fscanf(f, "%d", &x) != 1) exit(3); x = ((x % 2) + 2) % 2; }
        for (auto& x : Wv[r]) { if (fscanf(f, "%d", &x) != 1) exit(3); x = ((x % 2) + 2) % 2; }
    }
    fclose(f);
    T.assign(NT, 0); F.assign(NT, 0);
    for (int i = 0; i < M_; i++) for (int j = 0; j < K_; j++) for (int l = 0; l < N_; l++)
        T[idx(static_cast<int>(static_cast<std::size_t>(i) * static_cast<std::size_t>(K_) + j), static_cast<int>(static_cast<std::size_t>(j) * static_cast<std::size_t>(N_) + l), static_cast<int>(static_cast<std::size_t>(i) * static_cast<std::size_t>(N_) + l))] += 1;
    for (int r = 0; r < R; r++) for (int i = 0; i < A; i++) if (U[r][i]) for (int j = 0; j < B; j++) if (V[r][j])
        for (int k = 0; k < Cc; k++) if (Wv[r][k]) F[idx(i, j, k)]++;
    NW = (NT + 63) / 64; bvec.assign(NW, 0);
    for (int x = 0; x < NT; x++) {
        if ((F[x] - T[x]) % 2 != 0) { fprintf(stderr, "not a mod-2 decomposition at %d\n", x); exit(4); }
        if ((((F[x] - T[x]) / 2) % 2 + 2) % 2) setb(bvec, x);
    }
}

void kernel() {
    // rows of J^T: one per factor coordinate
    vector<vector<u64>> rows;
    for (int r = 0; r < R; r++) {
        for (int i = 0; i < A; i++) { vector<u64> v(NW, 0); for (int j = 0; j < B; j++) if (V[r][j]) for (int k = 0; k < Cc; k++) if (Wv[r][k]) setb(v, idx(i, j, k)); rows.push_back(v); }
        for (int j = 0; j < B; j++) { vector<u64> v(NW, 0); for (int i = 0; i < A; i++) if (U[r][i]) for (int k = 0; k < Cc; k++) if (Wv[r][k]) setb(v, idx(i, j, k)); rows.push_back(v); }
        for (int k = 0; k < Cc; k++) { vector<u64> v(NW, 0); for (int i = 0; i < A; i++) if (U[r][i]) for (int j = 0; j < B; j++) if (V[r][j]) setb(v, idx(i, j, k)); rows.push_back(v); }
    }
    int nv = rows.size();
    // full RREF
    vector<int> pivcol; int rk = 0;
    for (int col = 0; col < NT && rk < nv; col++) {
        int sel = -1;
        for (int r = rk; r < nv; r++) if (getb(rows[r], col)) { sel = r; break; }
        if (sel < 0) continue;
        swap(rows[sel], rows[rk]);
        for (int r = 0; r < nv; r++) if (r != rk && getb(rows[r], col)) for (int w = 0; w < NW; w++) rows[r][w] ^= rows[rk][w];
        pivcol.push_back(col); rk++;
    }
    vector<char> isp(NT, 0); for (int c : pivcol) isp[c] = 1;
    for (int x = 0; x < NT; x++) if (!isp[x]) freecols.push_back(x);
    K = freecols.size(); KW = (K + 63) / 64;
    // lambda_j = e_{f_j} + sum_i rows[i][f_j] e_{pivcol_i}
    S.assign(NT, vector<u64>(KW, 0));
    for (int j = 0; j < K; j++) {
        int fj = freecols[j];
        setb(S[fj], j);
        for (int i = 0; i < rk; i++) if (getb(rows[i], fj)) setb(S[pivcol[i]], j);
    }
    sigma.assign(KW, 0);
    for (int x = 0; x < NT; x++) if (getb(bvec, x)) for (int w = 0; w < KW; w++) sigma[w] ^= S[x][w];
    int sz = 0; for (auto w : sigma) sz |= (w != 0);
    printf("tensor %dx%dx%d rank %d equations %d variables %d rankJ %d leftkernel %d sigma_nonzero %d (mu>=1: %s)\n",
           A, B, Cc, R, NT, nv, rk, K, sz, sz ? "yes" : "no");
    fflush(stdout);
}

// flattening mode geometry: p index dimension d, rest list of (offsets) for each p-coordinate
int dimOf(int mode) { return mode == 1 ? A : mode == 2 ? B : Cc; }
int restOf(int mode) { return NT / dimOf(mode); }
int posOf(int mode, int p, int m) {
    if (mode == 1) return idx(p, m / Cc, m % Cc);
    if (mode == 2) return idx(m / Cc, p, m % Cc);
    return idx(m / B, m % B, p);
}

struct Elim {
    int KW_, K_;
    vector<vector<u64>> basis; vector<int> piv; vector<int> table;
    Elim(int K__) : KW_((K__ + 63) / 64), K_(K__), table(K__, -1) {}
    static int top(const vector<u64>& v, int KW_) { for (int w = KW_ - 1; w >= 0; w--) if (v[w]) return static_cast<int>(static_cast<std::size_t>(w) * 64u + 63u - static_cast<unsigned>(__builtin_clzll(v[w]))); return -1; }
    // returns reduced vector; inserts if nonzero
    bool insert(vector<u64> v) {
        while (true) { int h = top(v, KW_); if (h < 0) return false; if (table[h] < 0) { table[h] = basis.size(); basis.push_back(v); piv.push_back(h); return true; } auto& bv = basis[table[h]]; for (int w = 0; w <= h / 64; w++) v[w] ^= bv[w]; }
    }
    vector<u64> reduce(vector<u64> v) const {
        while (true) { int h = top(v, KW_); if (h < 0) return v; if (table[h] < 0) return v; auto& bv = basis[table[h]]; for (int w = 0; w <= h / 64; w++) v[w] ^= bv[w]; }
    }
};

// certificate c: c . basis = 0 for all, c . rho = 1 where rho = reduce(sigma) != 0.
// Basis is in echelon form w.r.t. highest bit; build c by back-substitution:
// choose f = top(rho) (a non-pivot position by construction), c = e_f, then for pivots in
// increasing order fix c[piv] so that c . basis_t = 0 (basis_t has highest bit piv_t; lower
// pivots already fixed).  Then c.rho: rho has bit f set, and rho's other bits ... we instead
// verify c.sigma == 1 explicitly and retry other free positions of rho if needed.
static inline int dotp(const vector<u64>& a, const vector<u64>& b) { u64 s = 0; for (size_t w = 0; w < a.size(); w++) s ^= a[w] & b[w]; return __builtin_parityll(s); }
bool certificate(const Elim& E, const vector<u64>& /*rho*/, vector<u64>& c) {
    // solve: c . basis_t = 0 for all t, c . sigma = 1. Generic F2 linear solve on K unknowns with
    // (#basis+1) equations, done by a small elimination on the transposed system.
    int nb = E.basis.size();
    vector<vector<u64>> eqs(nb + 1, vector<u64>(KW + 1, 0));
    for (int t = 0; t < nb; t++) for (int w = 0; w < KW; w++) eqs[t][w] = E.basis[t][w];
    for (int w = 0; w < KW; w++) eqs[nb][w] = sigma[w];
    // rhs bit stored at position K
    eqs[nb][K >> 6] |= 1ULL << (K & 63);
    int rows = nb + 1; vector<int> pc; int rk = 0;
    for (int col = 0; col < K && rk < rows; col++) {
        int sel = -1; for (int r = rk; r < rows; r++) if ((eqs[r][col >> 6] >> (col & 63)) & 1) { sel = r; break; }
        if (sel < 0) continue;
        swap(eqs[sel], eqs[rk]);
        for (int r = 0; r < rows; r++) if (r != rk && ((eqs[r][col >> 6] >> (col & 63)) & 1)) for (int w = 0; w <= KW; w++) eqs[r][w] ^= eqs[rk][w];
        pc.push_back(col); rk++;
    }
    for (int r = rk; r < rows; r++) if ((eqs[r][K >> 6] >> (K & 63)) & 1) return false; // inconsistent
    c.assign(KW, 0);
    for (int r = 0; r < rk; r++) if ((eqs[r][K >> 6] >> (K & 63)) & 1) c[pc[r] >> 6] |= 1ULL << (pc[r] & 63);
    return true;
}

void lambda_hex(const vector<u64>& c, string& out) {
    // lambda[x] = c . S[x]
    vector<u64> lam(NW, 0);
    for (int x = 0; x < NT; x++) if (dotp(c, S[x])) setb(lam, x);
    out.clear(); char buf[17];
    for (int w = NW - 1; w >= 0; w--) { snprintf(buf, 17, "%016llx", lam[w]); out += buf; }
}

void exhaustive(int mode, const char* certfile, int threads) {
    int d = dimOf(mode), nr = restOf(mode);
    u64 total = (1ULL << d) - 1;
    vector<u64> feasible_count(threads, 0), minrank(threads, 1ULL << 60), maxrank(threads, 0);
    vector<vector<int>> feas(threads);
    FILE* cf = certfile ? fopen(certfile, "w") : nullptr;
    mutex mu;
    auto worker = [&](int tid) {
        u64 lo = 1 + total * tid / threads, hi = 1 + total * (tid + 1) / threads; // gray indices [lo,hi)
        vector<vector<u64>> rows(nr, vector<u64>(KW, 0));
        u64 g0 = lo ^ (lo >> 1);
        for (int i = 0; i < d; i++) if ((g0 >> i) & 1) for (int m = 0; m < nr; m++) { auto& s = S[posOf(mode, i, m)]; for (int w = 0; w < KW; w++) rows[m][w] ^= s[w]; }
        string hex;
        for (u64 gi = lo; gi < hi; gi++) {
            u64 g = gi ^ (gi >> 1);
            if (gi > lo) {
                u64 gp = (gi - 1) ^ ((gi - 1) >> 1); int i = __builtin_ctzll(g ^ gp);
                for (int m = 0; m < nr; m++) { auto& s = S[posOf(mode, i, m)]; for (int w = 0; w < KW; w++) rows[m][w] ^= s[w]; }
            }
            Elim E(K);
            for (int m = 0; m < nr; m++) E.insert(rows[m]);
            auto rho = E.reduce(sigma);
            bool zero = Elim::top(rho, KW) < 0;
            u64 rk = E.basis.size();
            minrank[tid] = min(minrank[tid], rk); maxrank[tid] = max(maxrank[tid], rk);
            if (zero) { feasible_count[tid]++; if (feas[tid].size() < 50) feas[tid].push_back((int)g); }
            else if (cf) {
                vector<u64> c; if (!certificate(E, rho, c)) { fprintf(stderr, "cert failure\n"); exit(9); }
                lambda_hex(c, hex);
                lock_guard<mutex> lk(mu); fprintf(cf, "%d %llu %s\n", mode, g, hex.c_str());
            }
        }
    };
    vector<thread> th; for (int t = 0; t < threads; t++) th.emplace_back(worker, t); for (auto& x : th) x.join();
    if (cf) fclose(cf);
    u64 fc = 0, mn = 1ULL << 60, mx = 0; for (int t = 0; t < threads; t++) { fc += feasible_count[t]; mn = min(mn, minrank[t]); mx = max(mx, maxrank[t]); }
    printf("mode %d dim %d rest %d tested %llu feasible %llu excluded %llu syndrome_span_rank[min,max]=[%llu,%llu] => mu_%d %s\n",
           mode, d, nr, total, fc, total - fc, mn, mx, mode, fc == 0 ? ">= 2" : "= 1");
    for (int t = 0; t < threads; t++) for (int g : feas[t]) printf("  feasible p=%d\n", g);
    fflush(stdout);
}

bool test_subspace(int mode, const vector<u64>& ps, Elim& E) {
    int nr = restOf(mode);
    for (u64 p : ps) for (int m = 0; m < nr; m++) {
        vector<u64> v(KW, 0);
        for (int i = 0; i < dimOf(mode); i++) if ((p >> i) & 1) { auto& s = S[posOf(mode, i, m)]; for (int w = 0; w < KW; w++) v[w] ^= s[w]; }
        E.insert(v);
    }
    auto rho = E.reduce(sigma);
    return Elim::top(rho, KW) < 0;
}

// Given feasible subspace (ps), produce explicit E in C(D) with column space in span(ps):
// solve sigma = sum_{t,m} q_{t,m} s(p_t (x) e_m) by elimination with tracking.
vector<u64> explicitE(int mode, const vector<u64>& ps) {
    int nr = restOf(mode); int nvars = static_cast<int>(ps.size() * static_cast<std::size_t>(nr));
    vector<vector<u64>> gens; for (u64 p : ps) for (int m = 0; m < nr; m++) {
        vector<u64> v(KW, 0); for (int i = 0; i < dimOf(mode); i++) if ((p >> i) & 1) { auto& s = S[posOf(mode, i, m)]; for (int w = 0; w < KW; w++) v[w] ^= s[w]; } gens.push_back(v);
    }
    int TW = (nvars + 63) / 64;
    vector<vector<u64>> bas, tr; vector<int> table(K, -1);
    for (int g = 0; g < nvars; g++) {
        vector<u64> v = gens[g], t(TW, 0); t[g >> 6] |= 1ULL << (g & 63);
        while (true) { int h = Elim::top(v, KW); if (h < 0) break; if (table[h] < 0) { table[h] = bas.size(); bas.push_back(v); tr.push_back(t); break; } for (int w = 0; w < KW; w++) v[w] ^= bas[table[h]][w]; for (int w = 0; w < TW; w++) t[w] ^= tr[table[h]][w]; }
    }
    vector<u64> v = sigma, t(TW, 0);
    while (true) { int h = Elim::top(v, KW); if (h < 0) break; if (table[h] < 0) { fprintf(stderr, "infeasible\n"); exit(7); } for (int w = 0; w < KW; w++) v[w] ^= bas[table[h]][w]; for (int w = 0; w < TW; w++) t[w] ^= tr[table[h]][w]; }
    vector<u64> E(NW, 0);
    for (int g = 0; g < nvars; g++) if ((t[g >> 6] >> (g & 63)) & 1) {
        u64 p = ps[g / nr]; int m = g % nr;
        for (int i = 0; i < dimOf(mode); i++) if ((p >> i) & 1) { int x = posOf(mode, i, m); E[x >> 6] ^= 1ULL << (x & 63); }
    }
    return E;
}

void upper(int mode, int maxdim, long trials, unsigned seed) {
    int d = dimOf(mode);
    // coordinate subspaces of size 1..maxdim
    for (int k = 1; k <= maxdim; k++) {
        vector<int> sel(d, 0); fill(sel.begin(), sel.begin() + k, 1);
        long cnt = 0, feas = 0; vector<u64> firstfeas;
        do {
            vector<u64> ps; for (int i = 0; i < d; i++) if (sel[i]) ps.push_back(1ULL << i);
            Elim E(K); cnt++;
            if (test_subspace(mode, ps, E)) { feas++; if (firstfeas.empty()) firstfeas = ps; }
        } while (prev_permutation(sel.begin(), sel.end()));
        printf("mode %d coordinate-slice subspaces of dim %d: tested %ld feasible %ld\n", mode, k, cnt, feas);
        if (!firstfeas.empty()) {
            auto E = explicitE(mode, firstfeas);
            printf("  first feasible slices:"); for (u64 p : firstfeas) printf(" %d", __builtin_ctzll(p)); printf("\n");
            string hex; char buf[17]; for (int w = NW - 1; w >= 0; w--) { snprintf(buf, 17, "%016llx", E[w]); hex += buf; }
            printf("  E_hex %d %d %s\n", mode, k, hex.c_str());
            fflush(stdout);
            break;
        }
        fflush(stdout);
    }
    // random subspaces of dimension 2
    mt19937_64 rng(seed); long feas2 = 0;
    for (long t = 0; t < trials; t++) {
        u64 p1 = 0, p2 = 0; while (!p1) p1 = rng() & ((1ULL << d) - 1);
        while (!p2 || p2 == p1) p2 = rng() & ((1ULL << d) - 1);
        Elim E(K); vector<u64> ps = {p1, p2};
        if (test_subspace(mode, ps, E)) {
            if (!feas2) { auto Ex = explicitE(mode, ps); string hex; char buf[17]; for (int w = NW - 1; w >= 0; w--) { snprintf(buf, 17, "%016llx", Ex[w]); hex += buf; }
                printf("  random dim-2 feasible p1=%llu p2=%llu\n  E_hex %d 2 %s\n", p1, p2, mode, hex.c_str()); }
            feas2++;
        }
    }
    printf("mode %d random dim-2 subspaces: tested %ld feasible %ld\n", mode, trials, feas2);
    fflush(stdout);
}


static string hexE(const vector<u64>& E) { string hex; char buf[17]; for (int w = NW - 1; w >= 0; w--) { snprintf(buf, 17, "%016llx", E[w]); hex += buf; } return hex; }

// Exact witness for a given 2-dim subspace span(p1,p2) in mode 'mode'.
void witness(int mode, u64 p1, u64 p2) {
    Elim E(K); vector<u64> ps = {p1, p2};
    bool ok = test_subspace(mode, ps, E);
    printf("witness mode %d p1=%llu p2=%llu feasible %d span_rank %zu\n", mode, p1, p2, ok ? 1 : 0, E.basis.size());
    if (ok) { auto Ex = explicitE(mode, ps); printf("E_hex %d 2 %s\n", mode, hexE(Ex).c_str()); }
    fflush(stdout);
}

// Structured scan: p1 ranges over weight-1 vectors e_i, p2 over ALL nonzero vectors (Gray code).
// Exact quotient by V(p1) = span{s(p1 (x) e_m)}, then a random linear projection to PW*64 bits
// as a necessary-condition filter; every filter hit is re-tested exactly (no false positives reported).
#ifndef PW_WORDS
#define PW_WORDS 5
#endif
static const int PW = PW_WORDS;
typedef array<u64, PW> pv;
void scan(int mode, double seconds, unsigned seed, int first_p1) {
    auto t0 = chrono::steady_clock::now();
    int d = dimOf(mode), nr = restOf(mode);
    mt19937_64 rng(seed);
    // projection: bit k of output = parity(Rm[k] & v)
    vector<vector<u64>> Rm(static_cast<std::size_t>(PW) * 64u, vector<u64>(KW));
    for (auto& r : Rm) for (auto& w : r) w = rng();
    auto proj = [&](const vector<u64>& v) { pv o{}; for (std::size_t k = 0; k < Rm.size(); k++) if (dotp(Rm[k], v)) o[k >> 6] |= 1ULL << (k & 63); return o; };
    long hits = 0, exact = 0, done_p1 = 0; u64 tested = 0; bool timeout = false;
    for (int i1 = first_p1; i1 < d && !timeout; i1++) {
        // echelon basis of V(e_i1)
        Elim B1(K);
        for (int m = 0; m < nr; m++) B1.insert(S[static_cast<std::size_t>(posOf(mode, i1, m))]);
        vector<int> order(B1.basis.size()); iota(order.begin(), order.end(), 0);
        sort(order.begin(), order.end(), [&](int a, int b) { return B1.piv[a] > B1.piv[b]; });
        auto fullred = [&](vector<u64> v) { for (int t : order) { int h = B1.piv[t]; if ((v[static_cast<std::size_t>(h) >> 6] >> (h & 63)) & 1) for (int w = 0; w < KW; w++) v[w] ^= B1.basis[t][w]; } return v; };
        vector<vector<pv>> Q(d, vector<pv>(nr));
        for (int i = 0; i < d; i++) for (int m = 0; m < nr; m++) Q[i][m] = proj(fullred(S[static_cast<std::size_t>(posOf(mode, i, m))]));
        pv sg = proj(fullred(sigma));
        vector<pv> rows(nr, pv{});
        u64 total = (1ULL << d);
        for (u64 gi = 1; gi < total; gi++) {
            u64 g = gi ^ (gi >> 1), gp = (gi - 1) ^ ((gi - 1) >> 1);
            int i = __builtin_ctzll(g ^ gp);
            for (int m = 0; m < nr; m++) for (int w = 0; w < PW; w++) rows[m][w] ^= Q[i][m][w];
            if ((g & ~(1ULL << i1)) == 0) continue; // p2 in span(p1)
            tested++;
            // eliminate (top-bit echelon) and test sg
            pv bas[PW * 64]; int tbl[PW * 64]; for (int k = 0; k < PW * 64; k++) tbl[k] = -1; int nb = 0;
            auto top = [](const pv& v) { for (int w = PW - 1; w >= 0; w--) if (v[w]) return static_cast<int>(static_cast<std::size_t>(w) * 64u + 63u - static_cast<unsigned>(__builtin_clzll(v[w]))); return -1; };
            for (int m = 0; m < nr; m++) { pv v = rows[m]; while (true) { int h = top(v); if (h < 0) break; if (tbl[h] < 0) { tbl[h] = nb; bas[nb++] = v; break; } for (int w = 0; w < PW; w++) v[w] ^= bas[tbl[h]][w]; } }
            pv v = sg; bool in = true; while (true) { int h = top(v); if (h < 0) break; if (tbl[h] < 0) { in = false; break; } for (int w = 0; w < PW; w++) v[w] ^= bas[tbl[h]][w]; }
            if (in) {
                hits++;
                Elim E(K); vector<u64> ps = {1ULL << i1, g};
                if (test_subspace(mode, ps, E)) { exact++; if (exact <= 3) { printf("FEASIBLE mode %d p1=%llu p2=%llu\n", mode, 1ULL << i1, g); fflush(stdout); } }
            }
            if ((gi & 4095) == 0) { double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count(); if (el > seconds) { timeout = true; break; } }
        }
        if (!timeout) done_p1++;
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("scan mode %d first_p1 %d weight1_p1_completed %ld/%d pairs_tested %llu filter_hits %ld exact_feasible %ld seconds %.1f %s\n",
           mode, first_p1, done_p1, d - first_p1, tested, hits, exact, el, timeout ? "TIMEOUT" : "COMPLETE");
    fflush(stdout);
}


// Exact box test.  Given a 2-dim mode-1 subspace span(p1,p2) and a 2-dim mode-2 subspace
// span(q1,q2), enumerate the affine set  C(D) intersect span(p_a (x) q_b (x) e_l)  and report the
// minimum mode-3 rank.  For every element of mode-3 rank <= 2 the induced 2x2x2 tensor is
// classified: rank <= 2 or tangent (alpha(x)b(x)c + a(x)beta(x)c + a(x)b(x)gamma) means an
// unrestricted rank-(R+2) local mod-4 lift exists; it is printed as E_hex.
static int t222(const array<array<array<int,2>,2>,2>& t) { int v = 0; for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) for (int c = 0; c < 2; c++) if (t[a][b][c]) v |= 1 << (a * 4 + b * 2 + c); return v; }
void box(u64 p1, u64 p2, u64 q1, u64 q2) {
    // reachable set for Delta = 2 inside 2x2x2 over F2
    vector<int> r1; for (int a = 1; a < 4; a++) for (int b = 1; b < 4; b++) for (int c = 1; c < 4; c++) { int v = 0; for (int x = 0; x < 2; x++) for (int y = 0; y < 2; y++) for (int z = 0; z < 2; z++) if (((a >> x) & 1) && ((b >> y) & 1) && ((c >> z) & 1)) v |= 1 << (x * 4 + y * 2 + z); r1.push_back(v); }
    vector<char> reach(256, 0); reach[0] = 1; for (int x : r1) { reach[x] = 1; for (int y : r1) reach[x ^ y] = 1; }
    for (int a = 1; a < 4; a++) for (int b = 1; b < 4; b++) for (int c = 1; c < 4; c++) for (int al = 0; al < 4; al++) for (int be = 0; be < 4; be++) for (int ga = 0; ga < 4; ga++) {
        int v = 0; for (int x = 0; x < 2; x++) for (int y = 0; y < 2; y++) for (int z = 0; z < 2; z++) {
            int bit = (((al >> x) & (b >> y) & (c >> z)) ^ ((a >> x) & (be >> y) & (c >> z)) ^ ((a >> x) & (b >> y) & (ga >> z))) & 1; if (bit) v |= 1 << (x * 4 + y * 2 + z); }
        reach[v] = 1; }
    u64 P[2] = {p1, p2}, Qv[2] = {q1, q2};
    int ng = static_cast<int>(4u * static_cast<std::size_t>(Cc)); vector<vector<u64>> gens; vector<vector<u64>> gt;
    for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) for (int l = 0; l < Cc; l++) {
        vector<u64> v(KW, 0), t(NW, 0);
        for (int i = 0; i < A; i++) if ((P[a] >> i) & 1) for (int j = 0; j < B; j++) if ((Qv[b] >> j) & 1) { int x = idx(i, j, l); for (int w = 0; w < KW; w++) v[w] ^= S[static_cast<std::size_t>(x)][w]; t[static_cast<std::size_t>(x) >> 6] ^= 1ULL << (x & 63); }
        gens.push_back(v); gt.push_back(t);
    }
    // elimination with tracking over ng generator coefficients (ng <= 128)
    vector<vector<u64>> bas; vector<array<u64,2>> tr; vector<int> table(K, -1); vector<array<u64,2>> kern;
    for (int g = 0; g < ng; g++) { vector<u64> v = gens[g]; array<u64,2> t{}; t[g >> 6] |= 1ULL << (g & 63);
        while (true) { int h = Elim::top(v, KW); if (h < 0) { kern.push_back(t); break; } if (table[h] < 0) { table[h] = bas.size(); bas.push_back(v); tr.push_back(t); break; } for (int w = 0; w < KW; w++) v[w] ^= bas[table[h]][w]; t[0] ^= tr[table[h]][0]; t[1] ^= tr[table[h]][1]; } }
    vector<u64> v = sigma; array<u64,2> part{}; bool feas = true;
    while (true) { int h = Elim::top(v, KW); if (h < 0) break; if (table[h] < 0) { feas = false; break; } for (int w = 0; w < KW; w++) v[w] ^= bas[table[h]][w]; part[0] ^= tr[table[h]][0]; part[1] ^= tr[table[h]][1]; }
    printf("box p=(%llu,%llu) q=(%llu,%llu) feasible %d kernel_dim %zu", p1, p2, q1, q2, feas ? 1 : 0, kern.size());
    if (!feas) { printf("\n"); fflush(stdout); return; }
    if (kern.size() > 24) { printf(" too_large\n"); fflush(stdout); return; }
    int minr = 99; long reachable = 0; u64 nk = 1ULL << kern.size();
    for (u64 mask = 0; mask < nk; mask++) {
        array<u64,2> y = part; for (std::size_t t = 0; t < kern.size(); t++) if ((mask >> t) & 1) { y[0] ^= kern[t][0]; y[1] ^= kern[t][1]; }
        // z_ab as bitmasks over l
        u64 z[4] = {0, 0, 0, 0};
        for (int g = 0; g < ng; g++) if ((y[g >> 6] >> (g & 63)) & 1) z[g / Cc] |= 1ULL << (g % Cc);
        // rank of {z0..z3}
        u64 hb[64] = {}; int rk = 0; for (int s2 = 0; s2 < 4; s2++) { u64 w = z[s2]; while (w) { int h = 63 - __builtin_clzll(w); if (!hb[h]) { hb[h] = w; rk++; break; } w ^= hb[h]; } }
        minr = min(minr, rk);
        if (rk <= 2) {
            // basis r1, r2 of span(z) (pad), coordinates of each z_ab
            u64 r[2] = {0, 0}; int nr2 = 0; for (int s2 = 0; s2 < 4 && nr2 < 2; s2++) { u64 w = z[s2]; if (!w) continue; if (nr2 == 1 && w == r[0]) continue; r[nr2++] = w; }
            if (nr2 < 2) { r[1] = (r[0] == 1ULL) ? 2ULL : 1ULL; }
            array<array<array<int,2>,2>,2> t{}; bool okc = true;
            for (int ab = 0; ab < 4; ab++) { int c0 = -1, c1 = -1; for (int x = 0; x < 2 && c0 < 0; x++) for (int yv = 0; yv < 2; yv++) if (((x ? r[0] : 0) ^ (yv ? r[1] : 0)) == z[ab]) { c0 = x; c1 = yv; break; } if (c0 < 0) { okc = false; break; } t[ab / 2][ab % 2][0] = c0; t[ab / 2][ab % 2][1] = c1; }
            if (okc && reach[t222(t)]) { reachable++; if (reachable == 1) { vector<u64> E(NW, 0); for (int g = 0; g < ng; g++) if ((y[g >> 6] >> (g & 63)) & 1) for (int w = 0; w < NW; w++) E[w] ^= gt[g][w]; printf(" LIFT_REACHABLE\nE_hex 0 2 %s\n", hexE(E).c_str()); } }
        }
    }
    printf(" min_mode3_rank %d delta2_reachable %ld\n", minr, reachable); fflush(stdout);
}

// For a fixed mode-1 subspace span(p1,p2): scan mode-2 subspaces span(q1,q2) with weight(q1) <= maxw
// and q2 over all vectors; necessary-condition filter (exact quotient by the q1 part, 128-bit
// random projection), then the exact box() test on every hit.
void boxscan(u64 p1, u64 p2, int maxw, unsigned seed) {
    u64 P[2] = {p1, p2};
    // G[j] = 2*Cc vectors s(p_a (x) e_j (x) e_l)
    vector<vector<vector<u64>>> G(B, vector<vector<u64>>(2u * static_cast<std::size_t>(Cc), vector<u64>(KW, 0)));
    for (int j = 0; j < B; j++) for (int a = 0; a < 2; a++) for (int l = 0; l < Cc; l++)
        for (int i = 0; i < A; i++) if ((P[a] >> i) & 1) { auto& sv = S[static_cast<std::size_t>(idx(i, j, l))]; auto& g = G[j][static_cast<std::size_t>(a) * Cc + l]; for (int w = 0; w < KW; w++) g[w] ^= sv[w]; }
    mt19937_64 rng(seed); vector<vector<u64>> Rm(128, vector<u64>(KW)); for (auto& r : Rm) for (auto& w : r) w = rng();
    typedef array<u64, 2> p2v;
    auto proj = [&](const vector<u64>& v) { p2v o{}; for (std::size_t k = 0; k < 128; k++) if (dotp(Rm[k], v)) o[k >> 6] |= 1ULL << (k & 63); return o; };
    long q1count = 0, hits = 0, boxes = 0; int ng = static_cast<int>(2u * static_cast<std::size_t>(Cc));
    for (u64 q1 = 1; q1 < (1ULL << B); q1++) {
        if (__builtin_popcountll(q1) > maxw) continue;
        q1count++;
        Elim B1(K);
        vector<vector<u64>> g1(ng, vector<u64>(KW, 0));
        for (int t = 0; t < ng; t++) { for (int j = 0; j < B; j++) if ((q1 >> j) & 1) for (int w = 0; w < KW; w++) g1[t][w] ^= G[j][t][w]; B1.insert(g1[t]); }
        vector<int> order(B1.basis.size()); iota(order.begin(), order.end(), 0);
        sort(order.begin(), order.end(), [&](int x, int y) { return B1.piv[x] > B1.piv[y]; });
        auto fullred = [&](vector<u64> v) { for (int t : order) { int h = B1.piv[t]; if ((v[static_cast<std::size_t>(h) >> 6] >> (h & 63)) & 1) for (int w = 0; w < KW; w++) v[w] ^= B1.basis[t][w]; } return v; };
        vector<vector<p2v>> Qp(B, vector<p2v>(ng)); for (int j = 0; j < B; j++) for (int t = 0; t < ng; t++) Qp[j][t] = proj(fullred(G[j][t]));
        p2v sg = proj(fullred(sigma)); vector<p2v> rows(ng, p2v{});
        for (u64 gi = 1; gi < (1ULL << B); gi++) {
            u64 g = gi ^ (gi >> 1), gp = (gi - 1) ^ ((gi - 1) >> 1); int jj = __builtin_ctzll(g ^ gp);
            for (int t = 0; t < ng; t++) { rows[t][0] ^= Qp[jj][t][0]; rows[t][1] ^= Qp[jj][t][1]; }
            if (g == q1) continue;
            p2v bas[128]; int tbl[128]; for (int k = 0; k < 128; k++) tbl[k] = -1; int nb = 0;
            auto top = [](const p2v& v) { if (v[1]) return 127 - __builtin_clzll(v[1]); if (v[0]) return 63 - __builtin_clzll(v[0]); return -1; };
            for (int t = 0; t < ng; t++) { p2v v = rows[t]; while (true) { int h = top(v); if (h < 0) break; if (tbl[h] < 0) { tbl[h] = nb; bas[nb++] = v; break; } v[0] ^= bas[tbl[h]][0]; v[1] ^= bas[tbl[h]][1]; } }
            p2v v = sg; bool in = true; while (true) { int h = top(v); if (h < 0) break; if (tbl[h] < 0) { in = false; break; } v[0] ^= bas[tbl[h]][0]; v[1] ^= bas[tbl[h]][1]; }
            if (in) { hits++; if (boxes < 20) { boxes++; box(p1, p2, q1, g); } }
        }
    }
    printf("boxscan p=(%llu,%llu) q1_weight<=%d q1_count %ld filter_hits %ld exact_boxes_run %ld\n", p1, p2, maxw, q1count, hits, boxes); fflush(stdout);
}
int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    load(argv[1]); kernel();
    string cmd = argv[2];
    if (cmd == "ub") { upper(atoi(argv[3]), atoi(argv[4]), atol(argv[5]), static_cast<unsigned>(atoi(argv[6]))); return 0; }
    if (cmd == "wit") { witness(atoi(argv[3]), strtoull(argv[4], nullptr, 10), strtoull(argv[5], nullptr, 10)); return 0; }
    if (cmd == "box") { box(strtoull(argv[3], nullptr, 10), strtoull(argv[4], nullptr, 10), strtoull(argv[5], nullptr, 10), strtoull(argv[6], nullptr, 10)); return 0; }
    if (cmd == "boxscan") { boxscan(strtoull(argv[3], nullptr, 10), strtoull(argv[4], nullptr, 10), atoi(argv[5]), 7u); return 0; }
    if (cmd == "scan") { scan(atoi(argv[3]), atof(argv[4]), static_cast<unsigned>(atoi(argv[5])), argc > 6 ? atoi(argv[6]) : 0); return 0; }
    int mode = atoi(cmd.c_str());
    if (mode == 0) return 0;
    const char* cert = (argc > 3 && string(argv[3]) != "-") ? argv[3] : nullptr;
    int th = argc > 4 ? atoi(argv[4]) : 2;
    exhaustive(mode, cert, th);
    return 0;
}
