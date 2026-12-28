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
    A = M_ * K_; B = K_ * N_; Cc = M_ * N_; NT = (int)((size_t)A * (size_t)B * (size_t)Cc);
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
    static int top(const vector<u64>& v, int KW_) { for (int w = KW_ - 1; w >= 0; w--) if (v[w]) return w * 64 + 63 - __builtin_clzll(v[w]); return -1; }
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
bool certificate(const Elim& E, const vector<u64>& rho, vector<u64>& c) {
    (void)rho;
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


// ---------- exhaustive dim-2 subspace exclusion (mu_mode >= 3) with sound random projection ----------
// Projection Pi: F2^K -> F2^KP (KP random functionals).  sigma in span(V) implies Pi sigma in Pi span(V),
// so "Pi sigma not in Pi span" is a sound exclusion.  Inconclusive subspaces are re-tested exactly.
void pairs(int mode, int KP, u64 p1lo, u64 p1hi, unsigned seed) {
    if (KP > 1024) { fprintf(stderr, "KP too large\n"); exit(2); }
    int d = dimOf(mode), nr = restOf(mode), PW = KP / 64;
    mt19937_64 rng(seed);
    vector<vector<u64>> Cf(KP, vector<u64>(KW));
    for (auto& c : Cf) { for (auto& w : c) w = rng(); if (K % 64) c[KW - 1] &= (1ULL << (K % 64)) - 1; }
    auto proj = [&](const vector<u64>& v) { vector<u64> o(PW, 0); for (int t = 0; t < KP; t++) if (dotp(Cf[t], v)) o[t >> 6] |= 1ULL << (t & 63); return o; };
    vector<vector<u64>> SP(NT); for (int x = 0; x < NT; x++) SP[x] = proj(S[x]);
    vector<u64> sigP = proj(sigma);
    u64 tested = 0, inconclusive = 0, feasible = 0;
    auto top = [&](const u64* v) { for (int w = PW - 1; w >= 0; w--) if (v[w]) return w * 64 + 63 - __builtin_clzll(v[w]); return -1; };
    vector<u64> basis1((size_t)nr * PW), redS((size_t)d * nr * PW), rows((size_t)nr * PW), bas2((size_t)nr * PW);
    vector<int> tab1(KP), tab2(KP);
    for (u64 p1 = p1lo; p1 < p1hi; p1++) {
        if (p1 == 0) continue;
        // V'_{p1}
        fill(tab1.begin(), tab1.end(), -1); int nb1 = 0;
        for (int m = 0; m < nr; m++) {
            u64 v[16] = {0}; for (int i = 0; i < d; i++) if ((p1 >> i) & 1) { auto& s = SP[posOf(mode, i, m)]; for (int w = 0; w < PW; w++) v[w] ^= s[w]; }
            while (true) { int h = top(v); if (h < 0) break; if (tab1[h] < 0) { tab1[h] = nb1; memcpy(&basis1[(size_t)nb1 * PW], v, PW * 8); nb1++; break; } u64* b = &basis1[(size_t)tab1[h] * PW]; for (int w = 0; w < PW; w++) v[w] ^= b[w]; }
        }
        auto red1 = [&](u64* v) { while (true) { int h = top(v); if (h < 0 || tab1[h] < 0) { // continue reducing lower bits: full reduction
                    // full reduction: eliminate every pivot bit present
                    bool any = false; for (int hh = h - 1; hh >= 0 && h >= 0; hh--) {}
                    (void)any; break; }
                u64* b = &basis1[(size_t)tab1[h] * PW]; for (int w = 0; w < PW; w++) v[w] ^= b[w]; } };
        // full reduction modulo V'_{p1}: clear all pivot bits (scan pivots high to low)
        auto fullred = [&](u64* v) { for (int h = KP - 1; h >= 0; h--) if (tab1[h] >= 0 && ((v[h >> 6] >> (h & 63)) & 1)) { u64* b = &basis1[(size_t)tab1[h] * PW]; for (int w = 0; w < PW; w++) v[w] ^= b[w]; } };
        (void)red1;
        for (int i = 0; i < d; i++) for (int m = 0; m < nr; m++) { u64* v = &redS[((size_t)i * nr + m) * PW]; memcpy(v, SP[posOf(mode, i, m)].data(), PW * 8); fullred(v); }
        u64 sg[16]; memcpy(sg, sigP.data(), PW * 8); fullred(sg);
        if (top(sg) < 0) { fprintf(stderr, "projection degenerate at p1=%llu\n", p1); exit(11); }
        // Gray code over p2
        fill(rows.begin(), rows.end(), 0);
        u64 full = (1ULL << d);
        for (u64 gi = 1; gi < full; gi++) {
            u64 g = gi ^ (gi >> 1), gp = (gi - 1) ^ ((gi - 1) >> 1); int i = __builtin_ctzll(g ^ gp);
            const u64* src = &redS[(size_t)i * nr * PW]; u64* dst = rows.data();
            for (size_t w = 0; w < (size_t)nr * PW; w++) dst[w] ^= src[w];
            u64 p2 = g, p3 = p1 ^ g;
            if (!(p1 < p2 && p2 < p3)) continue;  // canonical: p1 = min, p2 = middle of {p1,p2,p3}
            tested++;
            fill(tab2.begin(), tab2.end(), -1); int nb2 = 0;
            for (int m = 0; m < nr; m++) {
                u64 v[16]; memcpy(v, &rows[(size_t)m * PW], PW * 8);
                while (true) { int h = top(v); if (h < 0) break; if (tab2[h] < 0) { tab2[h] = nb2; memcpy(&bas2[(size_t)nb2 * PW], v, PW * 8); nb2++; break; } u64* b = &bas2[(size_t)tab2[h] * PW]; for (int w = 0; w < PW; w++) v[w] ^= b[w]; }
            }
            u64 v[16]; memcpy(v, sg, PW * 8);
            while (true) { int h = top(v); if (h < 0) break; if (tab2[h] < 0) break; u64* b = &bas2[(size_t)tab2[h] * PW]; for (int w = 0; w < PW; w++) v[w] ^= b[w]; }
            if (top(v) < 0) {
                inconclusive++;
                Elim E(K); vector<u64> ps = {p1, p2};
                if (test_subspace(mode, ps, E)) { feasible++; printf("FEASIBLE dim-2 subspace p1=%llu p2=%llu\n", p1, p2); fflush(stdout); }
            }
        }
        if ((p1 & 1023) == 0) { fprintf(stderr, "p1=%llu tested=%llu inconclusive=%llu feasible=%llu\n", p1, tested, inconclusive, feasible); }
    }
    printf("pairs mode %d p1 in [%llu,%llu) KP %d: canonical 2-subspaces tested %llu inconclusive(after projection) %llu feasible %llu\n",
           mode, p1lo, p1hi, KP, tested, inconclusive, feasible);
}
int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    load(argv[1]); kernel();
    // mu2 <fac> pairs <mode> <KP> <p1lo> <p1hi> <seed>
    if (string(argv[2]) == "pairs") { pairs(atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], 0, 10), strtoull(argv[6], 0, 10), (unsigned)atoi(argv[7])); return 0; }
    return 0;
}
