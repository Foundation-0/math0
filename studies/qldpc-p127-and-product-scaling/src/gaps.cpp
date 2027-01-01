// Independent check from kernel bases obtained by binary elimination.
// Enumerate positive compositions of a circle into gaps between occupied bits.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using namespace std;
using Word = uint64_t;
constexpr int maxL = 24;
struct Images {
  Word slice[2][maxL];
};
static Images lookup[4][2048];
static int p, l, bound, weight;
static Word seen = 0, mask;
static void inspect(Word x, Word ties) {
  // Anchor a longest gap immediately before bit zero. Resolve equal gaps
  // by comparing the integers at every tied starting point.
  while (ties) {
    int r = __builtin_ctzll(ties);
    if ((((x >> r) | (x << (p - r))) & mask) < x)
      return;
    ties &= ties - 1;
  }
  ++seen;
  const auto &a = lookup[0][x & 2047], &b = lookup[1][(x >> 11) & 2047],
             &c = lookup[2][(x >> 22) & 2047], &d = lookup[3][x >> 33];
  for (int s = 0; s < 2; s++) {
    int total = weight;
    for (int j = 1; j < l; j++) {
      Word y = a.slice[s][j] ^ b.slice[s][j] ^ c.slice[s][j] ^ d.slice[s][j];
      int cost = __builtin_popcountll(y);
      if (cost < weight || total + cost + (l - 1 - j) * weight >= bound) {
        total = bound;
        break;
      }
      total += cost;
    }
    if (total < bound)
      throw runtime_error("shorter kernel word");
  }
}
static void fill_gaps(int gap, int end, int pos, int steps, Word x, Word ties) {
  if (steps == 1) {
    inspect(x | (Word(1) << end), ties | (Word(end - pos == gap) << end));
    return;
  }
  int low = max(pos + 1, end - (steps - 1) * gap),
      high = min(pos + gap, end - steps + 1);
  for (int i = low; i <= high; i++)
    fill_gaps(gap, end, i, steps - 1, x | (Word(1) << i),
              ties | (Word(i - pos == gap) << i));
}
int main() {
  int even;
  if (!(cin >> p >> l >> bound >> even) || p < 3 || p > 44 || l < 2 ||
      l > maxL || bound < 1 || bound >= p * l)
    throw runtime_error("dimensions");
  mask = (Word(1) << p) - 1;
  for (int s = 0; s < 2; s++)
    for (int i = 0; i < p; i++) {
      for (int j = 0; j < l; j++) {
        Word x;
        if (!(cin >> x) || x > mask)
          throw runtime_error("basis");
        lookup[i / 11][1 << (i % 11)].slice[s][j] = x;
      }
    }
  for (auto &block : lookup)
    for (int i = 1; i < 2048; i++)
      if (i & (i - 1)) {
        for (int s = 0; s < 2; s++)
          for (int j = 0; j < l; j++)
            block[i].slice[s][j] =
                block[i & (i - 1)].slice[s][j] ^ block[i & -i].slice[s][j];
      }
  Word choose = 1;
  for (weight = 1; weight * l < bound; weight++) {
    choose = choose * (p + 1 - weight) / weight;
    if (even && (weight % 2))
      continue;
    seen = 0;
    if (weight == 1)
      inspect(1, 0);
    else
      for (int h = (p + weight - 1) / weight; h <= p - weight + 1; h++)
        fill_gaps(h, p - h, 0, weight - 1, 1, 0);
    if (p * seen != choose)
      throw runtime_error("gap coverage");
    cout << weight << " " << seen << " UNSAT" << endl;
  }
}
