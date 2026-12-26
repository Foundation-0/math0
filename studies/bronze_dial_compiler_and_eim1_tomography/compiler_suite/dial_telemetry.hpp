// Step 3: lossless schedule telemetry. C++20, header only, no allocation.
#pragma once
#include <algorithm>
#include <array>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>

namespace dial {

// Transfers issued in one beat. For tile-order streams this pair is lossless. The signed value in-out is not.
struct Beat {
  std::uint16_t in = 0, out = 0;
  constexpr int net() const { return int{in} - int{out}; }  // fixes occupancy and H only; never use it as an identity
  constexpr auto operator<=>(const Beat&) const = default;
};

// Fixed-capacity (#I, #O) recorder. Call read()/write() per issue and tick() at the end of each beat.
// Once a count or the log would overflow, ok() stays false: the trace is refused rather than silently truncated.
template <std::size_t Capacity>
class PairCounter {
  std::array<Beat, Capacity> log_{};
  std::size_t size_ = 0;
  Beat now_{};
  bool ok_ = true;

 public:
  constexpr void read() { ok_ = ok_ && now_.in < 0xFFFF; now_.in = static_cast<std::uint16_t>(now_.in + ok_); }
  constexpr void write() { ok_ = ok_ && now_.out < 0xFFFF; now_.out = static_cast<std::uint16_t>(now_.out + ok_); }
  constexpr void tick() {
    ok_ = ok_ && size_ < Capacity;
    if (ok_) log_[size_++] = now_;
    now_ = {};
  }
  constexpr bool ok() const { return ok_; }
  constexpr std::span<const Beat> beats() const { return {log_.data(), size_}; }
};

// Rebuild the beat of every read and write from the pairs (each direction in tile order). False if the pairs do not describe n tiles.
constexpr bool reconstruct(std::span<const Beat> beats, std::span<std::int64_t> reads, std::span<std::int64_t> writes) {
  std::size_t r = 0, w = 0;
  for (std::size_t t = 0; t < beats.size(); ++t) {
    if (beats[t].in > reads.size() - r || beats[t].out > writes.size() - w) return false;
    for (int k = 0; k < beats[t].in; ++k) reads[r++] = static_cast<std::int64_t>(t);
    for (int k = 0; k < beats[t].out; ++k) writes[w++] = static_cast<std::int64_t>(t);
  }
  return r == reads.size() && w == writes.size();
}

// Per-run stall accounting. One sample per decision: could the next transfer issue, could the engine wait, and did it issue.
// Identity: early_waits() = blkWait - blkAsk + bubbles = waits taken although an issue was legal. Target 0 unless the plan waits on purpose.
class WaitCounters {
  std::int64_t blk_ask_ = 0, blk_wait_ = 0, bubbles_ = 0;

 public:
  constexpr void sample(bool ask_legal, bool wait_legal, bool issued, bool beat_empty) {
    blk_ask_ += !ask_legal;
    blk_wait_ += !wait_legal;
    bubbles_ += !issued && beat_empty;
  }
  constexpr std::int64_t early_waits() const { return blk_wait_ - blk_ask_ + bubbles_; }
  constexpr std::int64_t early_waits_without_bubbles() const { return blk_wait_ - blk_ask_; }  // wrong once latency > 1
  constexpr std::int64_t bubbles() const { return bubbles_; }
};

// Fixed-size summary of a load word (transfers per beat): moments of the falling backlog, plus box and extremum positions.
// It can prove two traces DIFFERENT. It can never prove them equal: it first collides at 13 transfers.
struct Enclosure {
  std::int64_t beats = 0, w1x2 = 0, w2x3 = 0;  // integrals of 1, rho, rho^2, scaled to integers
  std::array<std::int64_t, 4> load{}, backlog{};  // min, first position of min, max, first position of max
  constexpr auto operator<=>(const Enclosure&) const = default;
};
constexpr void fold_box(std::array<std::int64_t, 4>& b, std::int64_t pos, std::int64_t v) {
  if (pos == 0 || v < b[0]) { b[0] = v; b[1] = pos; }
  if (pos == 0 || v > b[2]) { b[2] = v; b[3] = pos; }
}
constexpr Enclosure enclose(std::span<const int> loads) {
  Enclosure e;
  std::int64_t rho = 0, pos = 0;
  for (int d : loads) rho += d;
  for (int d : loads) {
    const std::int64_t next = rho - d;
    fold_box(e.load, pos, d);
    if (pos) fold_box(e.backlog, pos - 1, rho);
    e.w1x2 += rho + next;
    e.w2x3 += rho * rho + rho * next + next * next;
    rho = next;
    ++pos;
  }
  e.beats = pos;
  return e;
}
enum class Verdict : std::uint8_t { different, unknown };
constexpr Verdict same_trace(const Enclosure& a, const Enclosure& b) { return a == b ? Verdict::unknown : Verdict::different; }

static_assert([] {  // the first collision: 13 transfers, distinct words, equal summaries
  constexpr std::array x{1, 1, 3, 1, 1, 2, 4}, y{1, 2, 1, 1, 3, 1, 4};
  return x != y && same_trace(enclose(x), enclose(y)) == Verdict::unknown;
}());
}  // namespace dial
