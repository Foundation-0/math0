// isomorph-free generation of simple graphs by one-vertex extension (new vertex of maximum degree),
// canonical form by individualisation-refinement with twin pruning.  n <= 11 (55 bit upper triangle).
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <mutex>
#include <thread>
#include <vector>
using u64 = std::uint64_t; using u32 = std::uint32_t;
inline unsigned nthreads() { const unsigned h = std::thread::hardware_concurrency(); return h ? h : 1; }
// run body(next) on every hardware thread; next(lo, hi) hands out blocks of [0, total)
template <class F> void parallel_blocks(size_t total, size_t block, F body) {
  std::atomic<size_t> cur{0}; auto next = [&](size_t& lo, size_t& hi) { lo = cur.fetch_add(block); hi = std::min(total, lo + block); return lo < total; };
  std::vector<std::thread> th; for (unsigned t = 0; t < nthreads(); t++) th.emplace_back([&] { body(next); });
  for (auto& t : th) t.join(); }
struct Gr { int n = 0; std::array<u32, 12> a{}; };
inline u64 pack(const Gr& g) { u64 r = 0; int b = 0; for (int i = 1; i < g.n; i++) for (int j = 0; j < i; j++, b++) if (g.a[(size_t)i] >> j & 1) r |= 1ull << b; return r; }
inline Gr unpack(u64 r, int n) { Gr g; g.n = n; int b = 0; for (int i = 1; i < n; i++) for (int j = 0; j < i; j++, b++) if (r >> b & 1) { g.a[(size_t)i] |= 1u << j; g.a[(size_t)j] |= 1u << i; } return g; }
struct Canon {
  const Gr* g; u64 best; bool have;
  using Cells = std::vector<u32>;
  void refine(Cells& c) {
    bool ch = true;
    while (ch) { ch = false;
      for (size_t s = 0; s < c.size() && !ch; s++) for (size_t t = 0; t < c.size(); t++) {
        if ((c[t] & (c[t] - 1)) == 0) continue;
        std::array<u32, 13> by{}; int lo = 99, hi = -1;
        for (u32 m = c[t]; m; m &= m - 1) { int v = __builtin_ctz(m); int d = __builtin_popcount(g->a[(size_t)v] & c[s]); by[(size_t)d] |= 1u << v; lo = std::min(lo, d); hi = std::max(hi, d); }
        if (lo == hi) continue;
        Cells nc(c.begin(), c.begin() + (long)t);
        for (int d = lo; d <= hi; d++) if (by[(size_t)d]) nc.push_back(by[(size_t)d]);
        nc.insert(nc.end(), c.begin() + (long)t + 1, c.end()); c.swap(nc); ch = true; break; } } }
  void rec(Cells c) {
    refine(c); size_t t = 0; while (t < c.size() && (c[t] & (c[t] - 1)) == 0) t++;
    if (t == c.size()) { Gr h; h.n = g->n; std::array<int, 12> pos{}; for (size_t i = 0; i < c.size(); i++) pos[(size_t)__builtin_ctz(c[i])] = (int)i;
      for (int v = 0; v < g->n; v++) for (u32 m = g->a[(size_t)v]; m; m &= m - 1) h.a[(size_t)pos[(size_t)v]] |= 1u << pos[(size_t)__builtin_ctz(m)];
      u64 p = pack(h); if (!have || p > best) { best = p; have = true; } return; }
    std::vector<int> done;
    for (u32 m = c[t]; m; m &= m - 1) { int v = __builtin_ctz(m); bool tw = false;
      for (int w : done) if (((g->a[(size_t)v] ^ g->a[(size_t)w]) & ~(1u << v | 1u << w)) == 0) { tw = true; break; }
      if (tw) continue;
      done.push_back(v);
      Cells nc(c.begin(), c.begin() + (long)t); nc.push_back(1u << v); nc.push_back(c[t] & ~(1u << v)); nc.insert(nc.end(), c.begin() + (long)t + 1, c.end()); rec(nc); } }
  u64 run(const Gr& x) { g = &x; have = false; best = 0; Cells c{(1u << x.n) - 1}; rec(c); return best; }
};
// all graphs on n vertices from all graphs on n-1 (sorted list of packed canonical forms).
// Complete: deleting a vertex of maximum degree from any graph on n vertices gives a graph on n-1 vertices.
inline std::vector<u64> extend(const std::vector<u64>& prev, int n) {
  constexpr size_t SH = 256; std::vector<std::vector<u64>> shard(SH); std::vector<std::mutex> mx(SH);
  auto uniq = [](std::vector<u64>& v) { std::sort(v.begin(), v.end()); v.erase(std::unique(v.begin(), v.end()), v.end()); };
  parallel_blocks(prev.size(), 64, [&](auto& next) {
    std::vector<u64> loc; Canon cn; size_t lo = 0, hi = 0;
    auto flush = [&] { uniq(loc); std::vector<std::vector<u64>> part(SH); for (u64 x : loc) part[(x * 0x9E3779B97F4A7C15ull) >> 56].push_back(x);
      for (size_t s = 0; s < SH; s++) { std::lock_guard<std::mutex> lk(mx[s]); shard[s].insert(shard[s].end(), part[s].begin(), part[s].end()); }
      loc.clear(); };
    while (next(lo, hi)) {
      for (size_t i = lo; i < hi; i++) {
        const Gr p = unpack(prev[i], n - 1);
        for (u32 s = 0; s < (1u << (n - 1)); s++) {
          const int d = __builtin_popcount(s); bool ok = true;
          for (int v = 0; v < n - 1 && ok; v++) { ok = __builtin_popcount(p.a[(size_t)v]) + (int)(s >> v & 1) <= d; }
          if (!ok) continue;
          Gr g = p; g.n = n; g.a[(size_t)(n - 1)] = s;
          for (int v = 0; v < n - 1; v++) { if (s >> v & 1) g.a[(size_t)v] |= 1u << (n - 1); }
          loc.push_back(cn.run(g)); } }
      if (loc.size() > 1000000) flush(); }
    flush(); });
  parallel_blocks(SH, 1, [&](auto& next) { size_t lo = 0, hi = 0; while (next(lo, hi)) uniq(shard[lo]); });
  std::vector<u64> out; for (auto& s : shard) out.insert(out.end(), s.begin(), s.end());
  std::sort(out.begin(), out.end()); return out; }
// Hammer-Simeone: split iff sum_{i<=h} d_i = h(h-1) + sum_{i>h} d_i, h = max{i : d_i >= i-1}
inline bool is_split(const Gr& g) {
  std::array<int, 12> cnt{};  // counting sort of the degrees, decreasing
  for (int i = 0; i < g.n; i++) cnt[(size_t)__builtin_popcount(g.a[(size_t)i])]++;
  int pos = 0, h = 0, L = 0, R = 0;
  for (int pass = 0; pass < 2; pass++) { pos = 0;
    for (int d = 11; d >= 0; d--) for (int c = 0; c < cnt[(size_t)d]; c++) { pos++; if (pass == 0) { if (d >= pos - 1) h = pos; } else if (pos <= h) L += d; else R += d; } }
  return L == h * (h - 1) + R; }
