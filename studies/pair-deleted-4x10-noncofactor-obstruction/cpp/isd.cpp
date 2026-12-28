// Randomised information-set decoding (Prange / Lee-Brickell p<=3) for the
// minimum weight of nontrivial CSS logicals: vectors v with H v = 0 and v not in
// rowspace(G), restricted to a set of allowed column blocks (shortened code).
// Usage: isd <codefile> <sector X|Z> <blocksize-s|0> <iters> <seed> <seconds> <pmax>
//   sector Z: v in ker H_X, nontrivial w.r.t. rowspace(H_Z) (bounds d_Z); X: swapped.
//   s = 0: full code; s > 0: every s-subset of the 10 column blocks.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using Vec = std::vector<u64>;

static size_t W(size_t n) { return (n + 63u) / 64u; }
static inline bool getb(const Vec& v, size_t i) { return (v[i >> 6] >> (i & 63u)) & 1u; }
static inline void flipb(Vec& v, size_t i) { v[i >> 6] ^= (u64(1) << (i & 63u)); }
static inline size_t pc(const Vec& v) {
  size_t s = 0;
  for (u64 x : v) s += static_cast<size_t>(__builtin_popcountll(x));
  return s;
}

struct Span {  // RREF pivots for membership testing
  std::vector<Vec> rows;
  std::vector<size_t> piv;
  size_t n = 0;
  void build(const std::vector<Vec>& in, size_t nn) {
    n = nn;
    for (const Vec& r0 : in) {
      Vec r = r0;
      for (size_t k = 0; k < rows.size(); ++k)
        if (getb(r, piv[k]))
          for (size_t w = 0; w < r.size(); ++w) r[w] ^= rows[k][w];
      size_t p = n;
      for (size_t i = 0; i < n; ++i)
        if (getb(r, i)) { p = i; break; }
      if (p == n) continue;
      for (size_t k = 0; k < rows.size(); ++k)
        if (getb(rows[k], p))
          for (size_t w = 0; w < r.size(); ++w) rows[k][w] ^= r[w];
      rows.push_back(r);
      piv.push_back(p);
    }
  }
  bool contains(Vec r) const {
    for (size_t k = 0; k < rows.size(); ++k)
      if (getb(r, piv[k]))
        for (size_t w = 0; w < r.size(); ++w) r[w] ^= rows[k][w];
    for (u64 x : r)
      if (x) return false;
    return true;
  }
};

int main(int argc, char** argv) {
  if (argc < 8) {
    std::fprintf(stderr, "usage: isd code sector s iters seed seconds pmax\n");
    return 2;
  }
  std::ifstream f(argv[1]);
  size_t n = 0, P = 0, mx = 0, mz = 0;
  f >> n >> P >> mx >> mz;
  std::string line;
  std::getline(f, line);
  std::vector<std::vector<size_t>> HX(mx), HZ(mz);
  for (size_t i = 0; i < mx + mz; ++i) {
    std::getline(f, line);
    std::istringstream is(line);
    size_t c;
    while (is >> c) (i < mx ? HX[i] : HZ[i - mx]).push_back(c);
  }
  const char sector = argv[2][0];
  const size_t s = static_cast<size_t>(std::atoi(argv[3]));
  const u64 iters = static_cast<u64>(std::atoll(argv[4]));
  const u64 seed = static_cast<u64>(std::atoll(argv[5]));
  const double secs = std::atof(argv[6]);
  const int pmax = std::atoi(argv[7]);
  const auto& H = (sector == 'Z') ? HX : HZ;
  const auto& G = (sector == 'Z') ? HZ : HX;
  const size_t nb = n / P;  // number of column blocks (10)
  std::vector<Vec> Gd;
  for (const auto& r : G) {
    Vec v(W(n), 0);
    for (size_t c : r) flipb(v, c);
    Gd.push_back(v);
  }
  Span other;
  other.build(Gd, n);
  std::mt19937_64 rng(seed);
  auto t0 = std::chrono::steady_clock::now();
  auto elapsed = [&]() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  };
  // block subsets
  std::vector<std::vector<size_t>> subsets;
  if (s == 0 || s >= nb) {
    std::vector<size_t> all;
    for (size_t b = 0; b < nb; ++b) all.push_back(b);
    subsets.push_back(all);
  } else {
    for (u64 m = 0; m < (u64(1) << nb); ++m)
      if (static_cast<size_t>(__builtin_popcountll(m)) == s) {
        std::vector<size_t> sub;
        for (size_t b = 0; b < nb; ++b)
          if ((m >> b) & 1u) sub.push_back(b);
        subsets.push_back(sub);
      }
  }
  size_t global_best = n + 1, global_min_nonzero = n + 1;
  std::vector<size_t> best_vec;
  u64 total_it = 0;
  for (const auto& sub : subsets) {
    std::vector<size_t> cols;  // local -> global
    for (size_t b : sub)
      for (size_t r = 0; r < P; ++r) cols.push_back(b * P + r);
    const size_t nl = cols.size(), wl = W(nl);
    std::vector<long> g2l(n, -1);
    for (size_t i = 0; i < nl; ++i) g2l[cols[i]] = static_cast<long>(i);
    // restricted H rows (only rows touching allowed columns matter; outside columns forced 0)
    std::vector<Vec> Hl;
    for (const auto& r : H) {
      Vec v(wl, 0);
      bool any = false;
      for (size_t c : r)
        if (g2l[c] >= 0) { flipb(v, static_cast<size_t>(g2l[c])); any = true; }
      if (any) Hl.push_back(v);
    }
    // RREF of Hl -> nullspace basis
    std::vector<size_t> piv;
    std::vector<Vec> R;
    {
      Span sp;
      sp.build(Hl, nl);
      R = sp.rows;
      piv = sp.piv;
    }
    std::vector<char> isp(nl, 0);
    for (size_t p : piv) isp[p] = 1;
    std::vector<Vec> basis;
    for (size_t fcol = 0; fcol < nl; ++fcol) {
      if (isp[fcol]) continue;
      Vec v(wl, 0);
      flipb(v, fcol);
      for (size_t k = 0; k < R.size(); ++k)
        if (getb(R[k], fcol)) flipb(v, piv[k]);
      basis.push_back(v);
    }
    const size_t kd = basis.size();
    size_t sub_best = n + 1, sub_min_nonzero = n + 1;
    if (kd == 0) {
      std::printf("subset");
      for (size_t b : sub) std::printf(" %zu", b);
      std::printf(" dim 0\n");
      continue;
    }
    auto consider = [&](const Vec& v, size_t w) {
      if (w < sub_min_nonzero) sub_min_nonzero = w;
      if (w >= sub_best && w >= global_best) return;
      Vec gv(W(n), 0);
      std::vector<size_t> idx;
      for (size_t i = 0; i < nl; ++i)
        if (getb(v, i)) { flipb(gv, cols[i]); idx.push_back(cols[i]); }
      for (const auto& r : H) {  // exact syndrome check
        size_t par = 0;
        for (size_t c : r) par += getb(gv, c) ? 1u : 0u;
        if (par & 1u) { std::fprintf(stderr, "syndrome bug\n"); std::exit(3); }
      }
      if (other.contains(gv)) return;
      if (w < sub_best) sub_best = w;
      if (w < global_best) { global_best = w; best_vec = idx; }
    };
    std::vector<size_t> perm(nl);
    for (size_t i = 0; i < nl; ++i) perm[i] = i;
    std::vector<Vec> M;
    u64 it = 0;
    for (; it < iters; ++it) {
      if (elapsed() > secs) break;
      std::shuffle(perm.begin(), perm.end(), rng);
      M = basis;
      size_t rk = 0;
      for (size_t pi = 0; pi < nl && rk < kd; ++pi) {
        const size_t c = perm[pi];
        size_t p = rk;
        while (p < kd && !getb(M[p], c)) ++p;
        if (p == kd) continue;
        std::swap(M[p], M[rk]);
        for (size_t q = 0; q < kd; ++q)
          if (q != rk && getb(M[q], c))
            for (size_t w = 0; w < wl; ++w) M[q][w] ^= M[rk][w];
        ++rk;
      }
      Vec t(wl);
      for (size_t a = 0; a < kd; ++a) {
        consider(M[a], pc(M[a]));
        if (pmax >= 2)
          for (size_t b = a + 1; b < kd; ++b) {
            size_t w2 = 0;
            for (size_t w = 0; w < wl; ++w) {
              t[w] = M[a][w] ^ M[b][w];
              w2 += static_cast<size_t>(__builtin_popcountll(t[w]));
            }
            if (w2 < sub_best || w2 < sub_min_nonzero) consider(t, w2);
            if (pmax >= 3)
              for (size_t c3 = b + 1; c3 < kd; ++c3) {
                size_t w3 = 0;
                for (size_t w = 0; w < wl; ++w)
                  w3 += static_cast<size_t>(__builtin_popcountll(t[w] ^ M[c3][w]));
                if (w3 < sub_best) {
                  Vec t3(wl);
                  for (size_t w = 0; w < wl; ++w) t3[w] = t[w] ^ M[c3][w];
                  consider(t3, w3);
                }
              }
          }
      }
    }
    total_it += it;
    if (sub_min_nonzero < global_min_nonzero) global_min_nonzero = sub_min_nonzero;
    std::printf("subset");
    for (size_t b : sub) std::printf(" %zu", b);
    std::printf(" dim %zu iters %llu min_nonzero %zu min_nontrivial %zu\n", kd,
                static_cast<unsigned long long>(it), sub_min_nonzero,
                sub_best > n ? size_t(0) : sub_best);
    std::fflush(stdout);
  }
  std::printf("RESULT sector %c P %zu s %zu total_iters %llu min_nonzero %zu best_nontrivial %zu time %.1f\n",
              sector, P, s, static_cast<unsigned long long>(total_it), global_min_nonzero,
              global_best > n ? size_t(0) : global_best, elapsed());
  std::printf("WITNESS");
  for (size_t c : best_vec) std::printf(" %zu", c);
  std::printf("\n");
  return 0;
}
