// EXACT certifier (integer arithmetic only, no floating point).
//   mode "graphs N": every non-split simple graph on exactly N <= 10 vertices, every k in 1..floor((N-1)/2)
//                    (other k follow from gap_k(G) = gap_{N-1-k}(complement)).
//   mode "limits N": every graph H on exactly N <= 10 vertices, every inclusion-minimal Delta in {0,1}^H for which the
//                    hub configuration is non-split, every l in 1..N:  Phi_l = e(H)+l(l+1)/2-S_l(L(H)-diag Delta).
// Method: integer characteristic polynomial (Faddeev-LeVerrier), then #eigenvalues > a/256 = number of sign variations of
// 256^n p((y+a)/256), exact by Descartes' rule because p is real-rooted.  Least a with #(>a/256) <= i-1 gives mu_i <= a/256.
// Size: |coefficients in the Taylor shift| <= (1+256*10+2561)^10 < 2^124, so signed 128-bit never overflows.
#include "gen.hpp"
#include <cstdio>
#include <cstdlib>
#include <cstring>
using i64 = std::int64_t; using i128 = __int128;
constexpr int DEN = 256;
struct Poly { int n = 0; std::array<i64, 12> c{}; };  // sum c[i] x^i, monic
static Poly charpoly(const std::array<std::array<i64, 12>, 12>& A, int n) {  // arithmetic mod 2^64; the traces fit in 64 bits
  std::array<std::array<u64, 12>, 12> M{}, T{}; Poly p; p.n = n; p.c[(size_t)n] = 1; const auto N = (size_t)n;
  for (size_t k = 1; k <= N; k++) {
    for (size_t i = 0; i < N; i++) for (size_t j = 0; j < N; j++) { u64 s = 0; for (size_t t = 0; t < N; t++) s += (u64)A[i][t] * M[t][j]; T[i][j] = s; }
    for (size_t i = 0; i < N; i++) T[i][i] += (u64)p.c[N - k + 1];
    M = T; u64 tr = 0; for (size_t i = 0; i < N; i++) for (size_t t = 0; t < N; t++) tr += (u64)A[i][t] * M[t][i];
    i64 v = (i64)tr; if (v % (i64)k != 0) { std::fputs("inexact division\n", stderr); std::exit(3); }
    p.c[N - k] = -(v / (i64)k); }
  return p; }
static int above(const std::array<i128, 12>& P, int n, int a) {
  std::array<i128, 12> b = P;
  for (int i = 0; i < n; i++) for (int j = n - 1; j >= i; j--) b[(size_t)j] += b[(size_t)(j + 1)] * a;
  int var = 0, last = 0; for (int i = 0; i <= n; i++) { int s = b[(size_t)i] > 0 ? 1 : b[(size_t)i] < 0 ? -1 : 0; if (s == 0) continue; if (last != 0 && s != last) var++; last = s; }
  return var; }
// strict: t/256 > 2 - sqrt 2
static bool beats(i64 t) { i64 r = 2 * DEN - t; return r < 0 || r * r < 2 * (i64)DEN * DEN; }
static std::array<i64, 12> partial(const Poly& p, int kmax, int top) {  // partial[k] = 256 * (upper bound of S_k)
  std::array<i128, 12> P{}; i128 w = 1; for (int i = p.n; i >= 0; i--) { P[(size_t)i] = (i128)p.c[(size_t)i] * w; w *= DEN; }
  std::array<i64, 12> s{}; int hi = DEN * top;
  for (int i = 1; i <= kmax; i++) { int lo = -DEN - 1, h = hi; while (h - lo > 1) { int mid = lo + (h - lo) / 2; if (above(P, p.n, mid) <= i - 1) h = mid; else lo = mid; } s[(size_t)i] = s[(size_t)(i - 1)] + h; hi = h; }
  return s; }
int main(int argc, char** argv) {
  if (argc != 3) { std::fputs("usage: bfs_k3_exact graphs|limits N\n", stderr); return 2; }
  const bool lim = std::strcmp(argv[1], "limits") == 0; const int N = std::atoi(argv[2]);
  if (N < 2 || N > 10) return 2;
  std::vector<u64> L{0}; for (int n = 2; n <= N; n++) L = extend(L, n);
  long cases = 0, bad = 0, eq = 0; std::array<i64, 12> mn{}; mn.fill(1 << 30);
  std::mutex mtx;
  parallel_blocks(L.size(), 512, [&](auto& next) {
  std::array<i64, 12> loc{}; loc.fill(1 << 30); long tcases = 0, tbad = 0, teq = 0; size_t lo = 0, hi = 0;
  while (next(lo, hi)) for (size_t idx = lo; idx < hi; idx++) {
    const Gr g = unpack(L[idx], N); const bool sp = is_split(g); if (sp && !lim) continue;
    std::array<std::array<i64, 12>, 12> A{}; int m2 = 0;
    for (int x = 0; x < N; x++) { int d = __builtin_popcount(g.a[(size_t)x]); m2 += d; A[(size_t)x][(size_t)x] = d; for (int y = 0; y < N; y++) if (g.a[(size_t)x] >> y & 1) A[(size_t)x][(size_t)y] = -1; }
    const i64 m = m2 / 2; std::vector<u32> D;
    if (!sp) D.push_back(0);
    else { std::vector<u32> Ks; for (u32 K = 0; K < (1u << N); K++) { bool ok = true; for (int x = 0; x < N && ok; x++) ok = (K >> x & 1) ? ((g.a[(size_t)x] | 1u << x) & K) == K : (g.a[(size_t)x] & ~K) == 0; if (ok) Ks.push_back(K); }
      if (Ks.empty()) { std::fputs("split test mismatch\n", stderr); std::exit(3); }
      for (u32 S = 1; S < (1u << N); S++) { auto hit = [&](u32 Z) { for (u32 K : Ks) if (!(K & Z)) return false; return true; }; if (!hit(S)) continue; bool mini = true; for (u32 z = S; z; z &= z - 1) if (hit(S & ~(z & -z))) mini = false; if (mini) D.push_back(S); } }
    const int kmax = lim ? N : (N - 1) / 2;
    for (u32 S : D) { auto B = A; for (int x = 0; x < N; x++) if (S >> x & 1) B[(size_t)x][(size_t)x] -= 1;
      const auto s = partial(charpoly(B, N), kmax, N);
      for (int k = 1; k <= kmax; k++) { tcases++; const i64 t = DEN * (m + k * (k + 1) / 2) - s[(size_t)k];
        if (!beats(t)) { // the only admissible case: l = 1, H = P_3 + isolated vertices, Delta = indicator of the centre
          bool star = lim && k == 1 && m == 2 && __builtin_popcount(S) == 1 && __builtin_popcount(g.a[(size_t)__builtin_ctz(S)]) == 2; if (star) teq++; else tbad++; }
        loc[(size_t)k] = std::min(loc[(size_t)k], t); } } }
  std::lock_guard<std::mutex> lk(mtx); cases += tcases; bad += tbad; eq += teq;
  for (size_t k = 0; k < 12; k++) mn[k] = std::min(mn[k], loc[k]); });
  std::printf("%s N=%d all_graphs=%zu checked_pairs=%ld equality_P3=%ld violations=%ld lower_bounds_over_256:", argv[1], N, L.size(), cases, eq, bad);
  for (int k = 1; k <= (lim ? N : (N - 1) / 2); k++) std::printf(" %d:%lld", k, (long long)mn[(size_t)k]);
  std::puts(""); return bad ? 1 : 0; }
