// Exact minimum by branching on the lightest layer of a classical kernel word.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using U = uint64_t;
struct Enumerator {
  int w, p, g, l, a[64], best, sign, weight;
  U mask, winner, count = 0;
  U apply(U x, int k) const {
    return ((x << k) ^ (x >> (p - k)) ^ (x >> (k)) ^ (x << (p - k)) ^
            (w == 8 ? x : 0)) &
           mask;
  }
  void test(U x) {
    ++count;
    for (int direction : {1, -1}) {
      int d = weight;
      U y = x;
      for (int i = 0; i < l - 1; i++) {
        y = apply(y, a[direction > 0 ? i : l - 1 - i]);
        int b = __builtin_popcountll(y);
        if (b < weight) {
          d = best;
          break;
        }
        d += b;
      }
      if (d < best) {
        best = d;
        winner = x;
        sign = direction;
        std::cerr << "incumbent " << w << " " << p << " " << g << " " << d
                  << " " << sign << " " << x << "\n";
      }
    }
  }
  // Extend a lexicographically minimal rotation from the low end.
  void extend(U x, int pos, int period, int left) {
    if (left > p - pos)
      return;
    if (!left) {
      if (pos == p && p % period == 0)
        test(x);
      return;
    }
    bool b = (x >> (pos - period)) & 1;
    if (!b)
      extend(x, pos + 1, period, left);
    extend(x | (U(1) << pos), pos + 1, b ? period : pos + 1, left - 1);
  }
  void solve() {
    if ((w != 6 && w != 8) || p < 5 || p > 61 || g < 2 || g >= p)
      throw std::runtime_error("parameters");
    for (int i = 2; i * i <= p; i++)
      if (p % i == 0)
        throw std::runtime_error("prime required");
    mask = (U(1) << p) - 1;
    l = p / 2;
    best = p * l + 1;
    int t = 1;
    for (int i = 0; i < l; i++) {
      a[i] = t;
      t = t * g % p;
    }
    if (t != 1 && t != p - 1)
      throw std::runtime_error("layer symmetry");
    U x = 1;
    for (int i = 0; i < l; i++)
      x = apply(x, a[i]);
    if (x != (w == 6 ? mask ^ 1 : 1))
      throw std::runtime_error("closure");
    U bin = 1;
    for (weight = 1; weight * l < best && weight < p; weight++) {
      bin = bin * (p - weight + 1) / weight;
      if (w == 6 && (weight & 1))
        continue;
      count = 0;
      extend(0, 1, 1, weight);
      if (count * p != bin)
        throw std::runtime_error("orbit count");
      std::cout << "layer " << weight << " " << count << " " << best
                << std::endl;
    }
    std::cout << "minimum " << w << " " << p << " " << g << " " << best << " "
              << sign << " " << winner << std::endl;
  }
};
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  Enumerator run{};
  run.w = std::stoi(argv[1]);
  run.p = std::stoi(argv[2]);
  run.g = std::stoi(argv[3]);
  run.solve();
}
