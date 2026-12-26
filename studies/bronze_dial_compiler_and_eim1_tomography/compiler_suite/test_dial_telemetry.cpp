// Tests for dial_telemetry.hpp: 159-schedule clash counts, run identity, box+extremum collision.
#include "dial_telemetry.hpp"

#include <cstdio>
#include <map>
#include <string>
#include <utility>
#include <vector>

using namespace dial;

namespace {
int checks = 0;
bool check(const char* tag, bool ok, long long a, long long b) {
  std::printf("%s %s | %lld vs %lld\n", ok ? "ok  " : "FAIL", tag, a, b);
  checks += ok;
  return ok;
}
struct Lcg {
  std::uint64_t s;
  int operator()(int n) {
    s = s * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<int>((s >> 33) % static_cast<std::uint64_t>(n));
  }
};
struct Op { int tile; bool write; };
std::vector<Op> grouped(int n, int U) {
  std::vector<Op> o;
  for (int g = 0; g < n; g += U)
    for (int d = 0; d < 2; ++d)
      for (int i = g; i < std::min(n, g + U); ++i) o.push_back({i, d == 1});
  return o;
}
template <class F>
void compositions(int n, int cap, std::vector<int>& c, F& f) {
  if (n == 0) return f(c);
  for (int d = 1; d <= std::min(n, cap); ++d) {
    c.push_back(d);
    compositions(n - d, cap, c, f);
    c.pop_back();
  }
}
}  // namespace

int main() {
  bool ok = true;
  // The 159 dial schedules: 4 tiles, unit latency, every way to cut the program into beats that never reuse a buffer within a beat.
  long long total = 0, rebuilt = 0, signed_clash = 0, pair_clash = 0;
  for (const auto& [B, U] : {std::pair{1, 1}, {2, 1}, {4, 1}, {2, 2}, {4, 4}}) {
    const auto order = grouped(4, U);
    std::map<std::vector<int>, int> by_net;
    std::map<std::vector<Beat>, int> by_pair;
    std::vector<int> c;
    auto visit = [&](const std::vector<int>& cut) {
      PairCounter<8> pc;
      std::vector<std::int64_t> r(4), w(4), r2(4), w2(4);
      std::size_t k = 0;
      for (std::size_t t = 0; t < cut.size(); ++t) {
        unsigned used = 0;
        for (int j = 0; j < cut[t]; ++j, ++k) {
          const unsigned bit = 1U << (order[k].tile % B);
          if (used & bit) return;
          used |= bit;
          const auto i = static_cast<std::size_t>(order[k].tile);
          if (order[k].write) { pc.write(); w[i] = static_cast<std::int64_t>(t); }
          else { pc.read(); r[i] = static_cast<std::int64_t>(t); }
        }
        pc.tick();
      }
      ++total;
      rebuilt += pc.ok() && reconstruct(pc.beats(), r2, w2) && r == r2 && w == w2;
      std::vector<int> net;
      for (const Beat& b : pc.beats()) net.push_back(b.net());
      ++by_net[net];
      ++by_pair[{pc.beats().begin(), pc.beats().end()}];
    };
    compositions(8, 8, c, visit);
    for (const auto& kv : by_net) signed_clash += kv.second > 1;
    for (const auto& kv : by_pair) pair_clash += kv.second > 1;
  }
  ok &= check("T1 (#I,#O) pairs rebuild every one of the 159 schedules", total == 159 && rebuilt == total, rebuilt, total);
  ok &= check("T2 clash groups: pair counter 0, signed #I-#O 9", pair_clash == 0 && signed_clash == 9, pair_clash, signed_clash);

  // Random in-order runs at latency 1..5 with voluntary waits: the counter identity against a direct count.
  Lcg g{2};
  long long runs = 0, holds = 0, naive_wrong = 0, bubbles_unit = 0;
  for (; runs < 4000; ++runs) {
    const int B = 1 + g(4), L = 1 + g(5), P = 1 + g(3), n = 1 + g(8);
    const auto order = grouped(n, g(2) ? B : 1);
    std::vector<int> ready(static_cast<std::size_t>(B));
    int t = 0, in_beat = 0, issued[2] = {0, 0};
    long long direct = 0;
    std::size_t k = 0;
    WaitCounters wc;
    while (k < order.size() || in_beat) {
      const bool more = k < order.size();
      const Op op = more ? order[k] : Op{0, false};
      const auto buf = static_cast<std::size_t>(op.tile % B);
      const bool ask = more && ready[buf] <= t && issued[op.write] < P;
      const bool wait = in_beat > 0 || !ask;
      const bool go = ask && (!wait || g(4) > 0);
      wc.sample(ask, wait, go, in_beat == 0);
      if (go) {
        ready[buf] = t + L;
        ++issued[op.write];
        ++in_beat;
        ++k;
      } else {
        direct += ask;
        ++t;
        in_beat = issued[0] = issued[1] = 0;
      }
    }
    holds += wc.early_waits() == direct;
    naive_wrong += wc.early_waits_without_bubbles() != direct;
    bubbles_unit += L == 1 ? wc.bubbles() : 0;
  }
  ok &= check("T3 early_waits = blkWait - blkAsk + bubbles on every run", holds == runs, holds, runs);
  ok &= check("T4 without the bubble term it is wrong on many runs; at unit latency there are no bubbles", naive_wrong > 0 && bubbles_unit == 0, naive_wrong, bubbles_unit);

  // Box + extremum: exhaustive over all words with at most 4 transfers per beat.
  long long first = 0, classes = 0;
  std::string example;
  for (int n = 1; n <= 13; ++n) {
    std::map<Enclosure, std::vector<std::vector<int>>> cls;
    std::vector<int> c;
    auto visit = [&](const std::vector<int>& x) { cls[enclose(x)].push_back(x); };
    compositions(n, 4, c, visit);
    long long hit = 0;
    std::vector<std::vector<int>> least;
    for (const auto& kv : cls)
      if (kv.second.size() > 1) {
        ++hit;
        if (least.empty() || kv.second < least) least = kv.second;
      }
    if (hit && !first) {
      first = n;
      classes = hit;
      for (const auto& x : least) {
        for (int d : x) example += static_cast<char>('0' + d);
        example += ' ';
      }
    }
  }
  ok &= check("T5 box+extremum first collides at 13 transfers, in 4 classes", first == 13 && classes == 4 && example == "1131124 1211314 ", first, classes);
  std::printf("     example %s-> verdict UNKNOWN, never EQUAL\n", example.c_str());
  PairCounter<1> tiny;
  tiny.tick();
  tiny.tick();
  std::vector<std::int64_t> one(1);
  const Beat over[] = {{2, 0}};
  ok &= check("T6 an overfull log and impossible pairs are refused", !tiny.ok() && !reconstruct(over, one, one), 1, 1);
  if (!ok) return 1;
  std::printf("ALL %d CHECKS PASSED\n", checks);
  return 0;
}
