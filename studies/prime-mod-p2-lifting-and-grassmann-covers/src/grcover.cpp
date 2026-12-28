// Exact Grassmannian dual-cover test for the coset flattening rank mu_i(D) >= 3 over F2.
//
// Setting. D = sum_r u_r (x) v_r (x) w_r is a binary scheme with D = T (mod 2) for the
// matrix multiplication tensor T; b = (D - T)/2 mod 2 and J is the tangent map of D over F2.
// Let lambda_1..lambda_K be a basis of ker J^T and s(x) = (<lambda_j, x>)_j the syndrome.
// For a subspace U of the mode-i factor space F2^d (d = 16 for 4x4):
//     U is FEASIBLE  <=>  b in im J + U (x) F2^rest  <=>  s(b) in span{ s(u (x) e_m) }.
// If U is infeasible there is c in F2^K with c.s(b) = 1 and c.s(u (x) e_m) = 0, i.e. the
// tensor lambda = sum_j c_j lambda_j satisfies J^T lambda = 0, <lambda,b> = 1 and
// u^T flatten_i(lambda) = 0 for all u in U: a dual certificate killing every 2-subspace
// of U at once.
//
// Cover of Gr(2,16) used here (exact). Write F2^16 = A (+) B, A = bits 0..7, B = bits 8..15,
// identify A and B with GF(256) (modulus x^8+x^4+x^3+x+1).
//   * graph items g = alpha + 256*beta (65536 items): U_g = { (x, alpha*x + beta*x^2) },
//     dimension 8. A 2-subspace P with P cap B = 0 projects onto span(x1,x2) in A with
//     x1 != x2 nonzero; the 2x2 system alpha*x_t + beta*x_t^2 = y_t has determinant
//     x1*x2*(x1+x2) != 0, so P lies in exactly one U_g.
//   * line items x = 1..255 (255 items): U_x = span((x,0)) (+) B, dimension 9; contains
//     every P with P cap B != 0.
// If every item is infeasible then no 2-subspace is feasible, i.e. mu_i(D) >= 3.
// Feasible items are refined by testing every 2-subspace inside them.
//
// usage:
//   grcover <file.fac> info
//   grcover <file.fac> run <mode 1|2|3> <first_item> <end_item> <certfile or -> <seconds>
//   grcover <file.fac> pair <mode> <p1> <p2>          (single 2-subspace test)
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

typedef std::uint64_t u64;
typedef std::size_t sz;

static int Mm, Kk, Nn, R;
static sz DA, DB, DC, NT;
static std::vector<std::vector<int>> FU, FV, FW;
static std::vector<u64> bten;                 // b as NT-bit vector
static sz NWT;                                // words per tensor
static sz KD, KW;                             // kernel dimension and words
static std::vector<std::vector<u64>> lam;     // basis of ker J^T, each NT bits
static std::vector<std::vector<u64>> syn;     // syn[x] = s(e_x), K bits
static std::vector<u64> sigma;                // s(b)

static inline sz tidx(sz i, sz j, sz k) { return (i * DB + j) * DC + k; }
static inline void setbit(std::vector<u64>& v, sz x) { v[x >> 6] |= 1ULL << (x & 63); }
static inline int bitof(const u64* v, sz x) { return static_cast<int>((v[x >> 6] >> (x & 63)) & 1ULL); }

static void load(const char* path) {
    FILE* f = std::fopen(path, "r");
    if (!f) { std::fprintf(stderr, "cannot open %s\n", path); std::exit(3); }
    int sym = 0, kind = 0, den = 0;
    if (std::fscanf(f, "%d %d %d %d %d %d %d", &Mm, &Kk, &Nn, &sym, &kind, &R, &den) != 7) std::exit(3);
    if (sym != 0) std::exit(3);
    DA = static_cast<sz>(Mm) * static_cast<sz>(Kk);
    DB = static_cast<sz>(Kk) * static_cast<sz>(Nn);
    DC = static_cast<sz>(Mm) * static_cast<sz>(Nn);
    NT = DA * DB * DC;
    FU.assign(static_cast<sz>(R), std::vector<int>(DA));
    FV.assign(static_cast<sz>(R), std::vector<int>(DB));
    FW.assign(static_cast<sz>(R), std::vector<int>(DC));
    auto rd = [&](std::vector<int>& vec) {
        for (auto& x : vec) { if (std::fscanf(f, "%d", &x) != 1) std::exit(3); x = ((x % 2) + 2) % 2; }
    };
    for (sz r = 0; r < static_cast<sz>(R); r++) { rd(FU[r]); rd(FV[r]); rd(FW[r]); }
    std::fclose(f);
    // T(i*K+j, j*N+l, i*N+l) = 1 ; D integer count of the binary products
    std::vector<int> cnt(NT, 0);
    for (sz i = 0; i < static_cast<sz>(Mm); i++)
        for (sz j = 0; j < static_cast<sz>(Kk); j++)
            for (sz l = 0; l < static_cast<sz>(Nn); l++)
                cnt[tidx(i * static_cast<sz>(Kk) + j, j * static_cast<sz>(Nn) + l, i * static_cast<sz>(Nn) + l)] -= 1;
    for (sz r = 0; r < static_cast<sz>(R); r++)
        for (sz i = 0; i < DA; i++) if (FU[r][i])
            for (sz j = 0; j < DB; j++) if (FV[r][j])
                for (sz k = 0; k < DC; k++) if (FW[r][k]) cnt[tidx(i, j, k)] += 1;
    NWT = (NT + 63) / 64;
    bten.assign(NWT, 0);
    for (sz x = 0; x < NT; x++) {
        if (cnt[x] % 2 != 0) { std::fprintf(stderr, "not a mod-2 scheme at %zu\n", x); std::exit(4); }
        int h = cnt[x] / 2;
        if (((h % 2) + 2) % 2) setbit(bten, x);
    }
}

static void build_kernel() {
    std::vector<std::vector<u64>> rows;
    for (sz r = 0; r < static_cast<sz>(R); r++) {
        for (sz i = 0; i < DA; i++) {
            std::vector<u64> v(NWT, 0);
            for (sz j = 0; j < DB; j++) if (FV[r][j]) for (sz k = 0; k < DC; k++) if (FW[r][k]) setbit(v, tidx(i, j, k));
            rows.push_back(v);
        }
        for (sz j = 0; j < DB; j++) {
            std::vector<u64> v(NWT, 0);
            for (sz i = 0; i < DA; i++) if (FU[r][i]) for (sz k = 0; k < DC; k++) if (FW[r][k]) setbit(v, tidx(i, j, k));
            rows.push_back(v);
        }
        for (sz k = 0; k < DC; k++) {
            std::vector<u64> v(NWT, 0);
            for (sz i = 0; i < DA; i++) if (FU[r][i]) for (sz j = 0; j < DB; j++) if (FV[r][j]) setbit(v, tidx(i, j, k));
            rows.push_back(v);
        }
    }
    const sz nr = rows.size();
    std::vector<sz> piv;
    sz rk = 0;
    for (sz col = 0; col < NT && rk < nr; col++) {
        sz sel = nr;
        for (sz r = rk; r < nr; r++) if (bitof(rows[r].data(), col)) { sel = r; break; }
        if (sel == nr) continue;
        std::swap(rows[sel], rows[rk]);
        for (sz r = 0; r < nr; r++)
            if (r != rk && bitof(rows[r].data(), col))
                for (sz w = 0; w < NWT; w++) rows[r][w] ^= rows[rk][w];
        piv.push_back(col);
        rk++;
    }
    std::vector<char> isp(NT, 0);
    for (sz c : piv) isp[c] = 1;
    std::vector<sz> freec;
    for (sz x = 0; x < NT; x++) if (!isp[x]) freec.push_back(x);
    KD = freec.size();
    KW = (KD + 63) / 64;
    lam.assign(KD, std::vector<u64>(NWT, 0));
    syn.assign(NT, std::vector<u64>(KW, 0));
    for (sz j = 0; j < KD; j++) {
        setbit(lam[j], freec[j]);
        for (sz i = 0; i < rk; i++) if (bitof(rows[i].data(), freec[j])) setbit(lam[j], piv[i]);
        for (sz x = 0; x < NT; x++) if (bitof(lam[j].data(), x)) setbit(syn[x], j);
    }
    sigma.assign(KW, 0);
    for (sz x = 0; x < NT; x++) if (bitof(bten.data(), x)) for (sz w = 0; w < KW; w++) sigma[w] ^= syn[x][w];
}

// ---------------------------------------------------------------- mode geometry
static int MODE;
static sz DIM, REST;
static sz posof(sz p, sz m) {
    if (MODE == 1) return tidx(p, m / DC, m % DC);
    if (MODE == 2) return tidx(m / DC, p, m % DC);
    return tidx(m / DB, m % DB, p);
}
static std::vector<sz> meff;                   // effective rest columns
static std::vector<u64> tab;                   // tab[((h*NM + t)*256 + byte)*KW + w]
static sz NM;

static void build_mode(int mode) {
    MODE = mode;
    DIM = mode == 1 ? DA : mode == 2 ? DB : DC;
    REST = NT / DIM;
    if (DIM != 16) { std::fprintf(stderr, "this tool handles d_i = 16 only\n"); std::exit(5); }
    // concatenated vectors (s(e_0 (x) e_m) | ... | s(e_15 (x) e_m)) ; pick an independent subset
    const sz CW = DIM * KW;
    std::vector<std::vector<u64>> basis;
    std::vector<sz> pivbit;
    meff.clear();
    for (sz m = 0; m < REST; m++) {
        std::vector<u64> v(CW, 0);
        for (sz j = 0; j < DIM; j++) for (sz w = 0; w < KW; w++) v[j * KW + w] = syn[posof(j, m)][w];
        for (sz t = 0; t < basis.size(); t++) if (bitof(v.data(), pivbit[t])) for (sz w = 0; w < CW; w++) v[w] ^= basis[t][w];
        sz h = CW * 64;
        for (sz w = 0; w < CW; w++) if (v[w]) { h = w * 64 + static_cast<sz>(__builtin_ctzll(v[w])); break; }
        if (h == CW * 64) continue;
        for (sz t = 0; t < basis.size(); t++) if (bitof(basis[t].data(), h)) for (sz w = 0; w < CW; w++) basis[t][w] ^= v[w];
        basis.push_back(v); pivbit.push_back(h); meff.push_back(m);
    }
    NM = meff.size();
    tab.assign(2 * NM * 256 * KW, 0);
    for (sz h = 0; h < 2; h++)
        for (sz t = 0; t < NM; t++)
            for (sz by = 1; by < 256; by++) {
                sz low = static_cast<sz>(__builtin_ctzll(by));
                sz prev = by & (by - 1);
                u64* dst = &tab[((h * NM + t) * 256 + by) * KW];
                const u64* src = &tab[((h * NM + t) * 256 + prev) * KW];
                const std::vector<u64>& sv = syn[posof(h * 8 + low, meff[t])];
                for (sz w = 0; w < KW; w++) dst[w] = src[w] ^ sv[w];
            }
}

static inline void gen(unsigned u, sz t, u64* out) {
    const u64* a = &tab[((0 * NM + t) * 256 + (u & 255u)) * KW];
    const u64* b = &tab[((1 * NM + t) * 256 + ((u >> 8) & 255u)) * KW];
    for (sz w = 0; w < KW; w++) out[w] = a[w] ^ b[w];
}

// ---------------------------------------------------------------- M4RI-style elimination
struct Solver {
    std::vector<u64> M;          // rows x KW
    std::vector<u64> s;          // sigma copy
    std::vector<u64> T;          // table 256 x KW
    std::vector<sz> pivcol;      // pivot column of echelon row t
    sz nrows = 0, rank = 0;
    // returns true iff sigma in span(rows)
    bool run() {
        rank = 0; pivcol.clear();
        s = sigma;
        if (T.size() < 256 * KW) T.assign(256 * KW, 0);
        const sz KB = KD;
        for (sz c0 = 0; c0 < KB && rank < nrows; c0 += 8) {
            sz cend = std::min(KB, c0 + 8);
            sz pc[8]; sz np = 0;
            for (sz c = c0; c < cend; c++) {
                sz found = nrows;
                for (sz i = rank + np; i < nrows; i++) {
                    u64* ri = &M[i * KW];
                    int bit = bitof(ri, c);
                    for (sz t = 0; t < np; t++) if (bitof(ri, pc[t])) bit ^= bitof(&M[(rank + t) * KW], c);
                    if (bit) { found = i; break; }
                }
                if (found == nrows) continue;
                u64* rf = &M[found * KW];
                for (sz t = 0; t < np; t++) if (bitof(rf, pc[t])) { const u64* pr = &M[(rank + t) * KW]; for (sz w = c0 / 64; w < KW; w++) rf[w] ^= pr[w]; }
                if (found != rank + np) { u64* rd = &M[(rank + np) * KW]; for (sz w = 0; w < KW; w++) std::swap(rd[w], rf[w]); }
                const u64* nr = &M[(rank + np) * KW];
                for (sz t = 0; t < np; t++) { u64* pr = &M[(rank + t) * KW]; if (bitof(pr, c)) for (sz w = c0 / 64; w < KW; w++) pr[w] ^= nr[w]; }
                pc[np++] = c;
            }
            if (np == 0) {
                for (sz c = c0; c < cend; c++) if (bitof(s.data(), c)) return false;   // no pivot, sigma bit set
                continue;
            }
            const sz w0 = c0 / 64;
            const sz nent = static_cast<sz>(1) << np;
            for (sz w = w0; w < KW; w++) T[w] = 0;
            for (sz e = 1; e < nent; e++) {
                sz low = static_cast<sz>(__builtin_ctzll(e));
                const u64* src = &T[(e & (e - 1)) * KW];
                const u64* pr = &M[(rank + low) * KW];
                u64* dst = &T[e * KW];
                for (sz w = w0; w < KW; w++) dst[w] = src[w] ^ pr[w];
            }
            auto key = [&](const u64* r) { sz k = 0; for (sz t = 0; t < np; t++) k |= static_cast<sz>(bitof(r, pc[t])) << t; return k; };
            for (sz i = rank + np; i < nrows; i++) {
                u64* ri = &M[i * KW];
                sz k = key(ri);
                if (k) { const u64* tr = &T[k * KW]; for (sz w = w0; w < KW; w++) ri[w] ^= tr[w]; }
            }
            { sz k = key(s.data()); if (k) { const u64* tr = &T[k * KW]; for (sz w = w0; w < KW; w++) s[w] ^= tr[w]; } }
            for (sz t = 0; t < np; t++) pivcol.push_back(pc[t]);
            rank += np;
            // non-pivot columns of this block: remaining rows are zero there
            for (sz c = c0; c < cend; c++) {
                bool isp = false; for (sz t = 0; t < np; t++) if (pc[t] == c) isp = true;
                if (!isp && bitof(s.data(), c)) return false;
            }
        }
        for (sz w = 0; w < KW; w++) if (s[w]) return false;
        return true;
    }
    // after run() returned false: functional c with c.rows = 0, c.sigma = 1
    std::vector<u64> dual() const {
        std::vector<u64> c(KW, 0);
        sz f = KD;
        for (sz x = 0; x < KD; x++) if (bitof(s.data(), x)) { f = x; break; }
        if (f == KD) { std::fprintf(stderr, "dual: sigma reduced to zero\n"); std::exit(6); }
        setbit(c, f);
        // a_t = E_t[f] + sum_{u>t} a_u E_t[pc_u]
        std::vector<char> a(rank, 0);
        for (sz tt = rank; tt-- > 0;) {
            const u64* E = &M[tt * KW];
            int v = bitof(E, f);
            for (sz uu = tt + 1; uu < rank; uu++) if (a[uu] && bitof(E, pivcol[uu])) v ^= 1;
            a[tt] = static_cast<char>(v);
            if (v) setbit(c, pivcol[tt]);
        }
        return c;
    }
};

static bool test_subspace(Solver& S, const std::vector<unsigned>& basis, std::vector<u64>* lamout) {
    S.nrows = basis.size() * NM;
    S.M.assign(S.nrows * KW, 0);
    sz r = 0;
    for (unsigned u : basis) for (sz t = 0; t < NM; t++) gen(u, t, &S.M[(r++) * KW]);
    bool feas = S.run();
    if (!feas && lamout) {
        std::vector<u64> c = S.dual();
        lamout->assign(NWT, 0);
        for (sz j = 0; j < KD; j++) if (bitof(c.data(), j)) for (sz w = 0; w < NWT; w++) (*lamout)[w] ^= lam[j][w];
    }
    return feas;
}

// GF(256), modulus 0x11B
static unsigned gmul(unsigned a, unsigned b) {
    unsigned r = 0;
    while (b) { if (b & 1u) r ^= a; b >>= 1; a <<= 1; if (a & 0x100u) a ^= 0x11Bu; }
    return r & 255u;
}

static std::vector<unsigned> item_basis(sz item) {
    std::vector<unsigned> B;
    if (item < 65536) {
        unsigned al = static_cast<unsigned>(item & 255u), be = static_cast<unsigned>(item >> 8);
        for (unsigned k = 0; k < 8; k++) {
            unsigned x = 1u << k;
            unsigned y = gmul(al, x) ^ gmul(be, gmul(x, x));
            B.push_back(x | (y << 8));
        }
    } else {
        unsigned x = static_cast<unsigned>(item - 65535);
        B.push_back(x);
        for (unsigned k = 0; k < 8; k++) B.push_back(1u << (8 + k));
    }
    return B;
}

static unsigned span_vec(const std::vector<unsigned>& B, unsigned coef) {
    unsigned v = 0;
    for (sz i = 0; i < B.size(); i++) if ((coef >> i) & 1u) v ^= B[i];
    return v;
}

// ---------------------------------------------------------------- witness extraction
// For a feasible 2-subspace span(p1,p2): find E = sum c_(u,m) u (x) e_m (mode positions) with
// s(E) = s(b); then E - b lies in (ker J^T)^perp = im J. Printed as hex (bit x = tensor index x).
static void print_witness(unsigned p1, unsigned p2) {
    std::vector<unsigned> B{p1, p2};
    const sz ng = B.size() * NM;
    const sz TWd = (ng + 63) / 64;
    std::vector<std::vector<u64>> rows(ng), tr(ng);
    for (sz r = 0; r < ng; r++) {
        rows[r].assign(KW, 0); gen(B[r / NM], r % NM, rows[r].data());
        tr[r].assign(TWd, 0); setbit(tr[r], r);
    }
    std::vector<u64> s = sigma, st(TWd, 0);
    std::vector<sz> piv; sz rk = 0;
    for (sz c = 0; c < KD && rk < ng; c++) {
        sz sel = ng;
        for (sz r = rk; r < ng; r++) if (bitof(rows[r].data(), c)) { sel = r; break; }
        if (sel == ng) continue;
        std::swap(rows[sel], rows[rk]); std::swap(tr[sel], tr[rk]);
        for (sz r = 0; r < ng; r++) if (r != rk && bitof(rows[r].data(), c)) { for (sz w = 0; w < KW; w++) rows[r][w] ^= rows[rk][w]; for (sz w = 0; w < TWd; w++) tr[r][w] ^= tr[rk][w]; }
        if (bitof(s.data(), c)) { for (sz w = 0; w < KW; w++) s[w] ^= rows[rk][w]; for (sz w = 0; w < TWd; w++) st[w] ^= tr[rk][w]; }
        piv.push_back(c); rk++;
    }
    for (sz w = 0; w < KW; w++) if (s[w]) { std::printf("witness: infeasible\n"); return; }
    std::vector<u64> E(NWT, 0);
    for (sz g = 0; g < ng; g++) if (bitof(st.data(), g)) {
        unsigned u = B[g / NM]; sz m = meff[g % NM];
        for (sz j = 0; j < DIM; j++) if ((u >> j) & 1u) E[posof(j, m) >> 6] ^= 1ULL << (posof(j, m) & 63);
    }
    std::printf("witness mode %d p1=%u p2=%u feasible 1\nE_hex %d 2 ", MODE, p1, p2, MODE);
    for (sz w = NWT; w-- > 0;) std::printf("%016llx", static_cast<unsigned long long>(E[w]));
    std::printf("\n");
}

// ---------------------------------------------------------------- fast pair scan
// p1 from a list; p2 over all of F2^16 (Gray code), skipping p2 with bit lowbit(p1) set
// (span(p1,p2) = span(p1,p2+p1)). Exact quotient by V(p1), 256-bit random projection
// filter, exact retest of every hit.
static void pairscan(const std::vector<unsigned>& p1s, double secs, unsigned seed, std::chrono::steady_clock::time_point t0) {
    typedef std::array<u64, 4> pv;
    std::vector<std::vector<u64>> Rm(256, std::vector<u64>(KW, 0));
    u64 st = 0x9E3779B97F4A7C15ULL ^ static_cast<u64>(seed);
    auto rnd = [&]() { st += 0x9E3779B97F4A7C15ULL; u64 z = st; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); };   // splitmix64 (non-linear over F2)
    for (auto& r : Rm) { for (auto& w : r) w = rnd(); if (KD % 64) r[KW - 1] &= (1ULL << static_cast<unsigned>(KD % 64)) - 1; }
    auto proj = [&](const std::vector<u64>& v) { pv o{}; for (sz k = 0; k < 256; k++) { u64 a = 0; for (sz w = 0; w < KW; w++) a ^= Rm[k][w] & v[w]; if (__builtin_popcountll(a) & 1) o[k >> 6] |= 1ULL << (k & 63); } return o; };
    sz done = 0, hits = 0, exact = 0; unsigned long long pairs = 0;
    std::vector<pv> Q(DIM * NM), rows(NM);
    for (unsigned p1 : p1s) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > secs) break;
        // RREF basis of V(p1)
        std::vector<std::vector<u64>> bas; std::vector<sz> pv_;
        for (sz t = 0; t < NM; t++) {
            std::vector<u64> v(KW); gen(p1, t, v.data());
            for (sz i = 0; i < bas.size(); i++) if (bitof(v.data(), pv_[i])) for (sz w = 0; w < KW; w++) v[w] ^= bas[i][w];
            sz h = KD; for (sz w = 0; w < KW; w++) if (v[w]) { h = w * 64 + static_cast<sz>(__builtin_ctzll(v[w])); break; }
            if (h == KD) continue;
            for (sz i = 0; i < bas.size(); i++) if (bitof(bas[i].data(), h)) for (sz w = 0; w < KW; w++) bas[i][w] ^= v[w];
            bas.push_back(v); pv_.push_back(h);
        }
        auto red = [&](std::vector<u64> v) { for (sz i = 0; i < bas.size(); i++) if (bitof(v.data(), pv_[i])) for (sz w = 0; w < KW; w++) v[w] ^= bas[i][w]; return v; };
        for (sz j = 0; j < DIM; j++) for (sz t = 0; t < NM; t++) { std::vector<u64> v(KW); gen(static_cast<unsigned>(1ULL << j), t, v.data()); Q[j * NM + t] = proj(red(v)); }
        pv sg = proj(red(sigma));
        const unsigned skip = p1 & (~p1 + 1u);
        for (auto& r : rows) r = pv{};
        unsigned g = 0;
        for (unsigned long long it = 1; it < (1ULL << DIM); it++) {
            unsigned j = static_cast<unsigned>(__builtin_ctzll(it));
            g ^= static_cast<unsigned>(1ULL << j);
            for (sz t = 0; t < NM; t++) for (sz w = 0; w < 4; w++) rows[t][w] ^= Q[j * NM + t][w];
            if ((g & skip) || g == 0) continue;
            pairs++;
            pv basv[256]; int tbl[256]; for (int k = 0; k < 256; k++) tbl[k] = -1; int nb = 0;
            auto top = [](const pv& v) { for (sz w = 4; w-- > 0;) if (v[w]) return static_cast<int>(w * static_cast<sz>(64) + static_cast<sz>(63 - __builtin_clzll(v[w]))); return -1; };
            for (sz t = 0; t < NM; t++) { pv v = rows[t]; while (true) { int h = top(v); if (h < 0) break; if (tbl[h] < 0) { tbl[h] = nb; basv[nb++] = v; break; } const pv& bb = basv[tbl[h]]; for (sz w = 0; w < 4; w++) v[w] ^= bb[w]; } }
            pv v = sg; bool in = true;
            while (true) { int h = top(v); if (h < 0) break; if (tbl[h] < 0) { in = false; break; } const pv& bb = basv[tbl[h]]; for (sz w = 0; w < 4; w++) v[w] ^= bb[w]; }
            if (!in) continue;
            hits++;
            Solver S2;
            if (test_subspace(S2, {p1, g}, nullptr)) { exact++; std::printf("FEASIBLE_PAIR p1 %u p2 %u\n", p1, g); std::fflush(stdout); }
        }
        done++;
    }
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("pairscan mode %d p1_done %zu/%zu pairs %llu filter_hits %zu exact_feasible %zu seconds %.1f %s\n", MODE, done, p1s.size(), pairs, hits, exact, el, done == p1s.size() ? "COMPLETE" : "PARTIAL");
}

// ---------------------------------------------------------------- dual spectrum probe (rank 1)
// Does A_dual = { lambda in ker J^T : <lambda,b> = 1 } contain lambda = u (x) Q (mode-i flattening
// of rank 1)?  For fixed u this is linear in Q (REST unknowns): <rho, u (x) Q> = 0 for every row
// rho of J^T, and <b, u (x) Q> = 1.
static void spectrum1(int mode) {
    // J^T rows as tensors
    std::vector<std::vector<u64>> rows;
    for (sz r = 0; r < static_cast<sz>(R); r++) {
        for (sz i = 0; i < DA; i++) { std::vector<u64> v(NWT, 0); for (sz j = 0; j < DB; j++) if (FV[r][j]) for (sz k = 0; k < DC; k++) if (FW[r][k]) setbit(v, tidx(i, j, k)); rows.push_back(v); }
        for (sz j = 0; j < DB; j++) { std::vector<u64> v(NWT, 0); for (sz i = 0; i < DA; i++) if (FU[r][i]) for (sz k = 0; k < DC; k++) if (FW[r][k]) setbit(v, tidx(i, j, k)); rows.push_back(v); }
        for (sz k = 0; k < DC; k++) { std::vector<u64> v(NWT, 0); for (sz i = 0; i < DA; i++) if (FU[r][i]) for (sz j = 0; j < DB; j++) if (FV[r][j]) setbit(v, tidx(i, j, k)); rows.push_back(v); }
    }
    rows.push_back(bten);              // last row: b
    const sz RW = (REST + 63) / 64;
    // slice[row][j] = REST-bit vector  m -> row[pos(j,m)]
    std::vector<u64> sl(rows.size() * DIM * RW, 0);
    for (sz q = 0; q < rows.size(); q++) for (sz j = 0; j < DIM; j++) for (sz m = 0; m < REST; m++)
        if (bitof(rows[q].data(), posof(j, m))) sl[(q * DIM + j) * RW + (m >> 6)] |= 1ULL << (m & 63);
    sz found = 0, fullrank = 0;
    std::vector<std::vector<u64>> bas(REST, std::vector<u64>(RW));
    std::vector<int> tbl(REST);
    for (unsigned u = 1; u < static_cast<unsigned>(1ULL << DIM); u++) {
        std::fill(tbl.begin(), tbl.end(), -1); sz nb = 0;
        auto contract = [&](sz q, std::vector<u64>& v) { std::fill(v.begin(), v.end(), 0); for (sz j = 0; j < DIM; j++) if ((u >> j) & 1u) for (sz w = 0; w < RW; w++) v[w] ^= sl[(q * DIM + j) * RW + w]; };
        std::vector<u64> v(RW);
        auto reduce_insert = [&](bool ins) {
            while (true) {
                sz h = REST; for (sz w = 0; w < RW; w++) if (v[w]) { h = w * 64 + static_cast<sz>(__builtin_ctzll(v[w])); break; }
                if (h == REST) return false;
                if (tbl[h] < 0) { if (ins) { tbl[h] = static_cast<int>(nb); bas[nb++] = v; } return true; }
                for (sz w = 0; w < RW; w++) v[w] ^= bas[static_cast<sz>(tbl[h])][w];
            }
        };
        for (sz q = 0; q + 1 < rows.size() && nb < REST; q++) { contract(q, v); reduce_insert(true); }
        if (nb == REST) { fullrank++; continue; }
        contract(rows.size() - 1, v);
        if (reduce_insert(false)) { found++; if (found <= 5) std::printf("RANK1_DUAL mode %d u %u (J-contraction rank %zu)\n", mode, u, nb); }
    }
    std::printf("spectrum1 mode %d u_tested 65535 contraction_full_rank %zu rank1_dual_found %zu\n", mode, fullrank, found);
}

// ---------------------------------------------------------------- round-based exact cover
// Round r: random basis (z_1..z_zd, x_1, x_2, y_1..y_yd) of F2^16, zd + 2 + yd = 16.
// Item (a,c), a,c in F2^yd:  U = Z (+) span(x_1 + Y a, x_2 + Y c), dimension zd + 2.
// Every 2-subspace P whose coordinates project isomorphically onto span(x_1,x_2) lies in exactly
// one item of the round (a, c = Y-parts of the two vectors of P with X-parts (1,0), (0,1)).
// Test: exact quotient by V(Z); 512-bit projection R1; exact quotient by span(R1 V(x_1+Ya))
// inside the projection; 256-bit projection R2; elimination.  Projections can only turn
// "infeasible" into "feasible", so every item marked infeasible is infeasible.
struct Round { std::vector<unsigned> g; std::vector<unsigned> coord; std::vector<u64> inf; };
static u64 smix(u64& st) { st += 0x9E3779B97F4A7C15ULL; u64 z = st; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }

template <sz W>
struct Ech {   // echelon basis keyed by top bit, full (canonical) reduction
    std::vector<std::array<u64, W>> b; std::vector<int> topb; int tbl[W * 64];
    void clear() { b.clear(); topb.clear(); for (sz k = 0; k < W * 64; k++) tbl[k] = -1; }
    static int top(const std::array<u64, W>& v) { for (sz w = W; w-- > 0;) if (v[w]) return static_cast<int>(w * 64 + 63) - __builtin_clzll(v[w]); return -1; }
    bool insert(std::array<u64, W> v) { while (true) { int h = top(v); if (h < 0) return false; if (tbl[h] < 0) { tbl[h] = static_cast<int>(b.size()); b.push_back(v); topb.push_back(h); return true; } const auto& bb = b[static_cast<sz>(tbl[h])]; for (sz w = 0; w < W; w++) v[w] ^= bb[w]; } }
    bool inspan(std::array<u64, W> v) const { while (true) { int h = top(v); if (h < 0) return true; if (tbl[h] < 0) return false; const auto& bb = b[static_cast<sz>(tbl[h])]; for (sz w = 0; w < W; w++) v[w] ^= bb[w]; } }
    std::array<u64, W> canon(std::array<u64, W> v) const {   // clears every pivot bit (linear)
        for (int h = static_cast<int>(W * 64) - 1; h >= 0; h--) if (tbl[h] >= 0 && ((v[static_cast<sz>(h) >> 6] >> (h & 63)) & 1ULL)) { const auto& bb = b[static_cast<sz>(tbl[h])]; for (sz w = 0; w < W; w++) v[w] ^= bb[w]; }
        return v;
    }
};

static bool invert16(const std::vector<unsigned>& g, std::vector<unsigned>& coord) {
    // g[k] = basis vector k (16-bit); coord[p] = coefficient vector of p
    unsigned m[16], inv[16];
    for (int i = 0; i < 16; i++) { m[i] = 0; inv[i] = 1u << i; }
    // matrix with columns g[k]: row i bit k = bit i of g[k]
    for (int i = 0; i < 16; i++) for (int k = 0; k < 16; k++) if ((g[static_cast<sz>(k)] >> i) & 1u) m[i] |= 1u << k;
    for (int c = 0; c < 16; c++) {
        int sel = -1; for (int i = c; i < 16; i++) if ((m[i] >> c) & 1u) { sel = i; break; }
        if (sel < 0) return false;
        std::swap(m[sel], m[c]); std::swap(inv[sel], inv[c]);
        for (int i = 0; i < 16; i++) if (i != c && ((m[i] >> c) & 1u)) { m[i] ^= m[c]; inv[i] ^= inv[c]; }
    }
    // now inv * Gmat = I : coordinate k of p = parity(inv[k] & p)
    coord.assign(65536, 0);
    for (unsigned p = 0; p < 65536; p++) { unsigned c = 0; for (int k = 0; k < 16; k++) if (__builtin_popcount(inv[k] & p) & 1) c |= 1u << k; coord[p] = c; }
    return true;
}

template <sz W1, sz W2>
static void rcover_t(int zd, int nrounds, unsigned seed, double secs, std::chrono::steady_clock::time_point t0, bool finish) {
    const int yd = 14 - zd;
    if (yd < 0 || yd > 14) { std::fprintf(stderr, "bad zd %d\n", zd); std::exit(5); }
    const unsigned nitems = static_cast<unsigned>(static_cast<sz>(1) << (static_cast<sz>(yd) * 2));
    typedef std::array<u64, W1> v8; typedef std::array<u64, W2> v4;
    u64 st = 0x5DEECE66DULL ^ (static_cast<u64>(seed) << 20);
    std::vector<Round> rounds;
    for (int r = 0; r < nrounds; r++) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > secs) break;
        Round rd;
        do { rd.g.clear(); for (int k = 0; k < 16; k++) rd.g.push_back(static_cast<unsigned>(smix(st) & 0xFFFFu)); } while (!invert16(rd.g, rd.coord));
        rd.inf.assign((static_cast<sz>(nitems) + 63) / 64, 0);
        // exact basis of V(Z) (RREF)
        std::vector<std::vector<u64>> bas; std::vector<sz> pvt;
        for (int i = 0; i < zd; i++) for (sz t = 0; t < NM; t++) {
            std::vector<u64> v(KW); gen(rd.g[static_cast<sz>(i)], t, v.data());
            for (sz q = 0; q < bas.size(); q++) if (bitof(v.data(), pvt[q])) for (sz w = 0; w < KW; w++) v[w] ^= bas[q][w];
            sz h = KD; for (sz w = 0; w < KW; w++) if (v[w]) { h = w * 64 + static_cast<sz>(__builtin_ctzll(v[w])); break; }
            if (h == KD) continue;
            for (sz q = 0; q < bas.size(); q++) if (bitof(bas[q].data(), h)) for (sz w = 0; w < KW; w++) bas[q][w] ^= v[w];
            bas.push_back(v); pvt.push_back(h);
        }
        std::vector<std::vector<u64>> R1(W1 * 64, std::vector<u64>(KW));
        for (auto& rr : R1) { for (auto& w : rr) w = smix(st); if (KD % 64) rr[KW - 1] &= (1ULL << static_cast<unsigned>(KD % 64)) - 1; }
        std::vector<v8> R2(W2 * 64); for (auto& rr : R2) for (auto& w : rr) w = smix(st);
        auto p1 = [&](std::vector<u64> v) { for (sz q = 0; q < bas.size(); q++) if (bitof(v.data(), pvt[q])) for (sz w = 0; w < KW; w++) v[w] ^= bas[q][w]; v8 o{}; for (sz k = 0; k < W1 * 64; k++) { u64 a = 0; for (sz w = 0; w < KW; w++) a ^= R1[k][w] & v[w]; if (__builtin_popcountll(a) & 1) o[k >> 6] |= 1ULL << (k & 63); } return o; };
        auto p2 = [&](const v8& v) { v4 o{}; for (sz k = 0; k < W2 * 64; k++) { u64 a = 0; for (sz w = 0; w < W1; w++) a ^= R2[k][w] & v[w]; if (__builtin_popcountll(a) & 1) o[k >> 6] |= 1ULL << (k & 63); } return o; };
        // projected generators: index 0 = x1, 1 = x2, 2.. = y_k
        const sz nv = static_cast<sz>(2 + yd);
        std::vector<v8> PG(nv * NM);
        for (sz q = 0; q < nv; q++) for (sz t = 0; t < NM; t++) { std::vector<u64> v(KW); gen(rd.g[static_cast<sz>(zd) + q], t, v.data()); PG[q * NM + t] = p1(v); }
        v8 sg8 = p1(sigma);
        std::vector<v8> rows1(NM);
        for (sz t = 0; t < NM; t++) rows1[t] = PG[0 * NM + t];
        Ech<W1> E1; Ech<W2> E2;
        std::vector<v4> W((nv - 1) * NM), rows2(NM);
        unsigned aa = 0;
        sz ninf = 0;
        for (unsigned ia = 0; ia < static_cast<unsigned>(static_cast<sz>(1) << yd); ia++) {
            if (ia) { unsigned j = static_cast<unsigned>(__builtin_ctz(ia)); aa ^= static_cast<unsigned>(1ULL << j); for (sz t = 0; t < NM; t++) for (sz w = 0; w < W1; w++) rows1[t][w] ^= PG[(2 + j) * NM + t][w]; }
            E1.clear(); for (sz t = 0; t < NM; t++) E1.insert(rows1[t]);
            for (sz q = 1; q < nv; q++) for (sz t = 0; t < NM; t++) W[(q - 1) * NM + t] = p2(E1.canon(PG[q * NM + t]));
            v4 sg4 = p2(E1.canon(sg8));
            for (sz t = 0; t < NM; t++) rows2[t] = W[0 * NM + t];
            unsigned cc = 0;
            for (unsigned ic = 0; ic < static_cast<unsigned>(static_cast<sz>(1) << yd); ic++) {
                if (ic) { unsigned j = static_cast<unsigned>(__builtin_ctz(ic)); cc ^= static_cast<unsigned>(1ULL << j); for (sz t = 0; t < NM; t++) for (sz w = 0; w < W2; w++) rows2[t][w] ^= W[(1 + j) * NM + t][w]; }
                E2.clear(); for (sz t = 0; t < NM; t++) E2.insert(rows2[t]);
                if (!E2.inspan(sg4)) { unsigned it = aa | (cc << yd); rd.inf[static_cast<sz>(it >> 6)] |= 1ULL << (it & 63); ninf++; }
            }
        }
        std::printf("round %d zd %d dimVZ %zu items %u infeasible %zu t %.1f\n", r, zd, bas.size(), nitems, ninf, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        std::fflush(stdout);
        rounds.push_back(std::move(rd));
    }
    if (!finish) return;
    // enumerate all 2-subspaces {p1 < p2 < p1^p2}
    const unsigned xm = static_cast<unsigned>(static_cast<sz>(3) << zd), ym = static_cast<unsigned>((static_cast<sz>(1) << yd) - 1);
    unsigned long long total = 0, uncovered = 0, feas = 0;
    std::vector<std::pair<unsigned, unsigned>> left;
    for (unsigned a = 1; a < 65536; a++) {
        const unsigned ta = 31u - static_cast<unsigned>(__builtin_clz(a));
        for (unsigned b = a + 1; b < 65536; b++) {
            if ((b >> ta) & 1u) continue;        // need a^b > b: top bit of a absent in b
            total++;
            bool cov = false;
            for (const Round& rd : rounds) {
                unsigned ca = rd.coord[a], cb = rd.coord[b];
                unsigned xa = (ca & xm) >> zd, xb = (cb & xm) >> zd;
                if (xa == 0 || xb == 0 || xa == xb) continue;     // X-parts must be a basis of F2^2
                unsigned v1 = 0, v2 = 0;                           // vectors with X-part 1 and 2
                unsigned cs[3] = {ca, cb, ca ^ cb}, xs[3] = {xa, xb, xa ^ xb};
                for (int q = 0; q < 3; q++) { if (xs[q] == 1u) v1 = cs[q]; if (xs[q] == 2u) v2 = cs[q]; }
                unsigned it = ((v1 >> (zd + 2)) & ym) | (((v2 >> (zd + 2)) & ym) << yd);
                if ((rd.inf[static_cast<sz>(it >> 6)] >> (it & 63)) & 1ULL) { cov = true; break; }
            }
            if (!cov) { uncovered++; if (left.size() < 20000000) left.push_back({a, b}); }
        }
    }
    std::printf("enumerated %llu two-subspaces (expected 715795115), uncovered %llu, t %.1f\n", total, uncovered, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
    std::fflush(stdout);
    Solver S2;
    unsigned long long tested = 0;
    for (auto& pr : left) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > secs + 60) break;
        tested++;
        if (test_subspace(S2, {pr.first, pr.second}, nullptr)) { feas++; std::printf("FEASIBLE_PAIR p1 %u p2 %u\n", pr.first, pr.second); std::fflush(stdout); }
    }
    std::printf("leftover exact tests %llu/%llu feasible %llu => %s t %.1f\n", tested, uncovered, feas,
                (tested == uncovered && feas == 0 && total == 715795115ULL) ? "ALL 2-SUBSPACES INFEASIBLE (mu >= 3)" : (feas ? "mu = 2 witness found" : "INCOMPLETE"),
                std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
}

static void rcover(int zd, int nrounds, unsigned seed, double secs, std::chrono::steady_clock::time_point t0, bool finish) {
    if (NM <= 220) rcover_t<8, 4>(zd, nrounds, seed, secs, t0, finish); else rcover_t<16, 8>(zd, nrounds, seed, secs, t0, finish);
}

int main(int argc, char** argv) {
    if (argc < 3) { std::fprintf(stderr, "usage: see header\n"); return 2; }
    auto t0 = std::chrono::steady_clock::now();
    load(argv[1]);
    build_kernel();
    std::string cmd = argv[2];
    if (cmd == "info") {
        std::printf("dims %zu %zu %zu rank %d kerJT %zu\n", DA, DB, DC, R, KD);
        for (int m = 1; m <= 3; m++) {
            build_mode(m);
            Solver S;
            sz tot = 0;
            for (unsigned i = 0; i < 16; i++) { std::vector<unsigned> B{static_cast<unsigned>(1ULL << i)}; S.nrows = NM; S.M.assign(NM * KW, 0); for (sz t = 0; t < NM; t++) gen(B[0], t, &S.M[t * KW]); S.run(); tot += S.rank; }
            std::printf("mode %d n_eff %zu avg_dimV(e_i) %.2f\n", m, NM, static_cast<double>(tot) / 16.0);
        }
        return 0;
    }
    int mode = std::atoi(argv[3]);
    build_mode(mode);
    if (cmd == "pair") {
        unsigned p1 = static_cast<unsigned>(std::strtoul(argv[4], nullptr, 10)), p2 = static_cast<unsigned>(std::strtoul(argv[5], nullptr, 10));
        Solver S; bool f = test_subspace(S, {p1, p2}, nullptr);
        std::printf("pair mode %d p1 %u p2 %u feasible %d rank %zu\n", mode, p1, p2, f ? 1 : 0, S.rank);
        return 0;
    }

    if (cmd == "rcover") { rcover(std::atoi(argv[4]), std::atoi(argv[5]), static_cast<unsigned>(std::atoi(argv[6])), std::atof(argv[7]), t0, argc > 8 && std::atoi(argv[8]) == 1); return 0; }
    if (cmd == "spectrum1") { spectrum1(mode); return 0; }
    if (cmd == "dbg") {
        // simple elimination: rank of V(p1), V(p1)+V(p2), and with sigma
        unsigned p1 = static_cast<unsigned>(std::strtoul(argv[4], nullptr, 10)), p2 = static_cast<unsigned>(std::strtoul(argv[5], nullptr, 10));
        auto rk = [&](std::vector<std::vector<u64>> rows) { sz r = 0; for (sz c = 0; c < KD; c++) { sz sel = rows.size(); for (sz i = r; i < rows.size(); i++) if (bitof(rows[i].data(), c)) { sel = i; break; } if (sel == rows.size()) continue; std::swap(rows[sel], rows[r]); for (sz i = r + 1; i < rows.size(); i++) if (bitof(rows[i].data(), c)) for (sz w = 0; w < KW; w++) rows[i][w] ^= rows[r][w]; r++; } return r; };
        std::vector<std::vector<u64>> A1, A2;
        for (sz t = 0; t < NM; t++) { std::vector<u64> v(KW); gen(p1, t, v.data()); A1.push_back(v); }
        for (sz t = 0; t < NM; t++) { std::vector<u64> v(KW); gen(p2, t, v.data()); A2.push_back(v); }
        auto A12 = A1; A12.insert(A12.end(), A2.begin(), A2.end());
        auto A12s = A12; A12s.push_back(sigma);
        std::printf("rk V(p1) %zu V(p2) %zu sum %zu sum+sigma %zu\n", rk(A1), rk(A2), rk(A12), rk(A12s));
        return 0;
    }
    if (cmd == "wit") { print_witness(static_cast<unsigned>(std::strtoul(argv[4], nullptr, 10)), static_cast<unsigned>(std::strtoul(argv[5], nullptr, 10))); return 0; }
    if (cmd == "pairscan") {
        // pairscan <mode> <weight> <first_index> <count> <seconds>: p1 = weight-w vectors in lexicographic order
        unsigned wt = static_cast<unsigned>(std::atoi(argv[4]));
        sz firsti = static_cast<sz>(std::strtoull(argv[5], nullptr, 10)), cnt = static_cast<sz>(std::strtoull(argv[6], nullptr, 10));
        std::vector<unsigned> all;
        for (unsigned v = 1; v < static_cast<unsigned>(1ULL << DIM); v++) if (static_cast<unsigned>(__builtin_popcount(v)) == wt) all.push_back(v);
        std::vector<unsigned> sel;
        for (sz i = firsti; i < all.size() && i < firsti + cnt; i++) sel.push_back(all[i]);
        std::printf("pairscan weight %u indices [%zu,%zu) of %zu\n", wt, firsti, firsti + sel.size(), all.size());
        pairscan(sel, std::atof(argv[7]), 1u, t0);
        return 0;
    }
    if (cmd != "run" || argc < 8) return 2;
    sz first = static_cast<sz>(std::strtoull(argv[4], nullptr, 10)), endi = static_cast<sz>(std::strtoull(argv[5], nullptr, 10));
    std::string certf = argv[6];
    double secs = std::atof(argv[7]);
    FILE* cf = nullptr;
    if (certf != "-") { cf = std::fopen(certf.c_str(), "wb"); if (!cf) return 7; }
    Solver S;
    sz done = 0, infeas = 0, feasU = 0, pairsInside = 0, feasPairs = 0;
    sz maxrank = 0, minrank = static_cast<sz>(-1);
    sz item = first;
    std::vector<u64> lamv;
    for (; item < endi; item++) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el > secs) break;
        std::vector<unsigned> B = item_basis(item);
        bool f = test_subspace(S, B, cf ? &lamv : nullptr);
        maxrank = std::max(maxrank, S.rank); minrank = std::min(minrank, S.rank);
        if (!f) {
            infeas++;
            if (cf) {
                unsigned char hdr[4] = {static_cast<unsigned char>(item & 255u), static_cast<unsigned char>((item >> 8) & 255u), static_cast<unsigned char>((item >> 16) & 255u), static_cast<unsigned char>(B.size())};
                std::fwrite(hdr, 1, 4, cf);
                for (unsigned u : B) { unsigned char e[2] = {static_cast<unsigned char>(u & 255u), static_cast<unsigned char>(u >> 8)}; std::fwrite(e, 1, 2, cf); }
                std::fwrite(lamv.data(), sizeof(u64), NWT, cf);
            }
        } else {
            feasU++;
            std::printf("FEASIBLE_ITEM %zu dim %zu rank %zu\n", item, B.size(), S.rank);
            // refine: every 2-subspace inside span(B), enumerated by coefficient pairs (c1 < c2, c2 not in {c1})
            const unsigned n = static_cast<unsigned>(B.size());
            const unsigned top = static_cast<unsigned>(1ULL << n);
            for (unsigned c1 = 1; c1 < top; c1++)
                for (unsigned c2 = c1 + 1; c2 < top; c2++) {
                    unsigned c3 = c1 ^ c2;
                    if (c3 < c2) continue;       // canonical: c1 < c2 < c1^c2
                    pairsInside++;
                    Solver S2;
                    if (test_subspace(S2, {span_vec(B, c1), span_vec(B, c2)}, nullptr)) {
                        feasPairs++;
                        std::printf("FEASIBLE_PAIR p1 %u p2 %u\n", span_vec(B, c1), span_vec(B, c2));
                    }
                }
        }
        done++;
    }
    if (cf) std::fclose(cf);
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("run mode %d items [%zu,%zu) done %zu next %zu infeasible %zu feasible_items %zu pairs_refined %zu feasible_pairs %zu rank_min %zu rank_max %zu n_eff %zu K %zu seconds %.1f %s\n",
                mode, first, endi, done, item, infeas, feasU, pairsInside, feasPairs, minrank, maxrank, NM, KD, el, item >= endi ? "COMPLETE" : "PARTIAL");
    return 0;
}
