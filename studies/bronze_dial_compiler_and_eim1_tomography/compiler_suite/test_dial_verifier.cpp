// Tests for dial_verifier.hpp.   (no argument) self-test | --grid | --streams  raw int32 dumps | --schedules  verdicts for stdin
#include "dial_verifier.hpp"

#include <cstdio>
#include <cstring>
#include <vector>

using namespace dial;

namespace {
struct Lcg {  // same recurrence as suite_common.LCG
  std::uint64_t s;
  int operator()(int n) {
    s = s * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<int>((s >> 33) % static_cast<std::uint64_t>(n));
  }
};
int checks = 0;
bool check(const char* tag, bool ok, long long a, long long b) {
  std::printf("%s %s | %lld/%lld\n", ok ? "ok  " : "FAIL", tag, a, b);
  checks += ok;
  return ok;
}
template <class F>
void grid(F f) {
  for (i64 B = 1; B <= 12; ++B)
    for (i64 a = 1; a <= 6; ++a)
      for (i64 b = 1; b <= 5; ++b)
        for (i64 P = 1; P <= 8; ++P)
          for (i64 n = 1; n <= 40; ++n) f(Machine{n, B, a, b, P, P});
}
struct Stream {
  std::vector<i64> need;
  std::size_t B;
  i64 L;
  std::size_t P;
};
template <class F>
void streams(F f) {
  Lcg g{3};
  for (int k = 0; k < 5000; ++k) {
    const int n = 2 + g(12);
    i64 t = g(8);
    Stream s{};
    for (int i = 0; i < n; ++i) s.need.push_back(t += g(5));
    s.B = static_cast<std::size_t>(1 + g(5));
    s.L = 1 + g(6);
    const std::size_t ports[] = {1, 2, static_cast<std::size_t>(kFree)};
    s.P = ports[g(3)];
    f(s);
  }
}
void put(i64 x) {
  const auto v = static_cast<std::int32_t>(x);
  std::fwrite(&v, sizeof v, 1, stdout);
}

int selftest() {
  bool ok = true;
  long long machines = 0, legal = 0, caught = 0, seen[6]{};
  std::vector<i64> r, w;
  grid([&](const Machine& m) {
    ++machines;
    const i64 h = m.read_lat + m.write_lat;
    r.clear();
    w.clear();
    for (i64 i = 0; i < m.n; ++i) {
      r.push_back(earliest_read(i, m.buffers, h, m.read_ports));
      w.push_back(r.back() + m.read_lat);
    }
    legal += verify(m, r, w) == Fault::none && w.back() + m.write_lat == t_optimal(m);
    // Every read already starts as early as possible, so moving any single tile one cycle earlier must be rejected.
    const auto k = static_cast<std::size_t>(machines * 7919 % m.n);
    --r[k];
    --w[k];
    const Fault f = verify(m, r, w);
    caught += f != Fault::none;
    ++seen[static_cast<int>(f)];
  });
  ok &= check("V1 closed-form schedules are legal and end at t_optimal", legal == machines && machines == 115200, legal, machines);
  ok &= check("V2 the same schedules with one tile a cycle early are rejected", caught == machines && seen[4] && seen[5] && seen[2], caught, machines);

  long long total = 0, feasible = 0, margin_only = 0, agree = 0, repaired = 0, minimal = 0, only_lead = 0, only_buf = 0, both = 0;
  streams([&](const Stream& s) {
    ++total;
    std::vector<i64> issue(s.need.size()), late(s.need.size()), shifted = s.need;
    const bool good = !prefetch(s.need, s.B, s.L, s.P, issue);
    const PrefetchSize z = size_prefetch(s.need, s.L, s.P, late);
    feasible += good;
    agree += good == (z.lead == 0 && s.B >= z.buffers);
    const auto runs = [&](i64 lead, std::size_t B) {
      for (std::size_t i = 0; i < shifted.size(); ++i) shifted[i] = s.need[i] + lead;
      return !prefetch(shifted, B, s.L, s.P, issue);
    };
    minimal += runs(z.lead, z.buffers) && (z.lead == 0 || !runs(z.lead - 1, s.need.size())) && (z.buffers == 1 || !runs(z.lead + 1000, z.buffers - 1));
    if (!good && margin_ok(s.need, s.B, s.L)) {
      ++margin_only;
      repaired += runs(z.lead, std::max(s.B, z.buffers));
      const bool more = z.buffers > s.B;
      only_lead += z.lead && !more;
      only_buf += !z.lead && more;
      both += z.lead && more;
    }
  });
  ok &= check("V3 forward plan agrees with the O(N) sizer on every stream (feasible/streams)", agree == total && total == 5000, feasible, total);
  ok &= check("V4 streams that pass the margin test and still stall are all caught", margin_only == 542, margin_only, total);
  ok &= check("V5 sizer output works, and one less lead or one less buffer never does", minimal == total, minimal, total);
  ok &= check("V6 every margin-only stall is repaired by (lead, buffers)", repaired == margin_only, repaired, margin_only);
  std::printf("     repair needed: lead only %lld, buffers only %lld, both %lld\n", only_lead, only_buf, both);

  const std::vector<i64> burst{10, 10, 10, 10, 12, 12, 12, 12};
  std::vector<i64> tmp(8);
  const auto need = [&](std::size_t P) { return size_prefetch(burst, 1, P, tmp).buffers; };
  const auto why = prefetch(burst, 4, 1, 1, tmp);
  ok &= check("V7 burst: margin says 4 buffers, one port needs 7, two need 6", margin_ok(burst, 4, 1) && need(1) == 7 && need(2) == 6 && need(kFree) == 4 && why && why->tile == 5 && why->why == Stall::port,
              static_cast<long long>(need(1)), static_cast<long long>(need(2)));
  // Serial stations in simple order: any B >= 2 behaves like two buffers with free issue.
  Lcg g{2};
  int same = 0;
  for (int k = 0; k < 500; ++k) {
    const auto n = static_cast<std::size_t>(1 + g(20));
    std::vector<i64> a(n), b(n), I(n), O(n);
    for (auto& x : a) x = 1 + g(9);
    for (auto& x : b) x = 1 + g(9);
    const i64 ref = maxplus(a, b, 2, false, I, O);
    same += maxplus(a, b, 2, true, I, O) == ref && maxplus(a, b, 9, true, I, O) == ref;
  }
  ok &= check("V8 max-plus serial-station collapse", same == 500, same, 500);
  const Machine bad{4, 0, 1, 1, 1, 1};
  ok &= check("V9 invalid machines are refused", !valid(bad) && verify(bad, burst, burst) != Fault::none, 1, 1);
  if (!ok) return 1;
  std::printf("ALL %d CHECKS PASSED\n", checks);
  return 0;
}

int schedules() {  // lines: n B a b PR PW PS then n reads and n writes. Prints one fault code per schedule.
  long long v[7];
  while (std::scanf("%lld %lld %lld %lld %lld %lld %lld", &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &v[6]) == 7) {
    if (v[0] < 1 || v[0] > 1000000) return 2;
    std::vector<i64> t(static_cast<std::size_t>(2 * v[0]));
    for (auto& x : t) {
      long long y;
      if (std::scanf("%lld", &y) != 1) return 2;
      x = y;
    }
    const std::span<const i64> s(t);
    const auto n = static_cast<std::size_t>(v[0]);
    std::printf("%d\n", static_cast<int>(verify({v[0], v[1], v[2], v[3], v[4], v[5], v[6]}, s.first(n), s.last(n))));
  }
  return 0;
}
}  // namespace

int main(int argc, char** argv) {
  const char* mode = argc > 1 ? argv[1] : "";
  if (!std::strcmp(mode, "--grid")) {
    grid([](const Machine& m) { put(t_simple(m)); put(t_optimal(m)); });
    return 0;
  }
  if (!std::strcmp(mode, "--streams")) {
    streams([](const Stream& s) {
      std::vector<i64> x(s.need.size());
      const auto f = prefetch(s.need, s.B, s.L, s.P, x);
      put(f ? static_cast<i64>(f->tile) : -1);
      put(margin_ok(s.need, s.B, s.L));
      const PrefetchSize z = size_prefetch(s.need, s.L, s.P, x);
      put(z.lead);
      put(static_cast<i64>(z.buffers));
    });
    return 0;
  }
  if (!std::strcmp(mode, "--schedules")) return schedules();
  return selftest();
}
