// Exact binary classical distances for sparse cyclic products.
// Lexicographic binary necklaces, with rotations of the input identified.
// For the weight-eight family, complements are distinct but cost n-d.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using U = std::uint64_t;
using std::cout;
template <int W, int P, int L> struct Model {
  static constexpr U mask = (U(1) << P) - 1;
  std::array<int, L> shifts;
  U count = 0, seed = 0;
  int best = P * L + 1, way = 0;
  U step(U x, int a) const {
    return (((x << a) | (x >> (P - a))) ^ ((x << (P - a)) | (x >> a)) ^ (W == 8 ? x : 0)) & mask;
  }
  void check(U input) {
    if (!input)
      return;
    const int wt = __builtin_popcountll(input);
    if ((W == 6 && wt % 2) || (W == 8 && wt > P / 2))
      return;
    ++count;
    for (int sign : {1, -1}) {
      U x = input;
      int d = wt;
      for (int i = 0; i < L - 1; i++) {
        x = step(x, shifts[sign > 0 ? i : L - 1 - i]);
        d += __builtin_popcountll(x);
      }
      if (d < best) {
        best = d;
        seed = input;
        way = sign;
      }
      if (W == 8 && L * P - d < best) {
        best = L * P - d;
        seed = mask ^ input;
        way = sign;
      }
    }
  }
  // Extend a word of current period 'per' by a copied bit or a larger bit.
  // Positions are stored from low to high. Endpoints must be full periods.
  void enumerate(int pos, int per, U x) {
    if (pos == P) {
      if (P % per == 0)
        check(x);
      return;
    }
    bool b = (x >> (pos - per)) & 1;
    enumerate(pos + 1, per, x | (U(b) << pos));
    if (!b)
      enumerate(pos + 1, pos + 1, x | (U(1) << pos));
  }
  void verify() {
    for (int i = 0; i < P; i++) {
      U x = U(1) << i;
      for (int a : shifts)
        x = step(x, a);
      if (x != ((U(1) << i) ^ (W == 6 ? mask : 0)))
        throw std::runtime_error("closure");
    }
    enumerate(1, 1, 0);
    if (count * P != (U(1) << (P - 1)) - 1)
      throw std::runtime_error("coverage");
    cout << W << " " << P << " " << L << " " << count << " " << way << " " << seed << " " << best
         << std::endl;
  }
};
int main() {
  Model<6, 31, 10>{{8, 12, 2, 14, 15, 6, 4, 7, 1, 3}}.verify();
  Model<6, 29, 14>{{7, 4, 10, 11, 13, 6, 2, 1, 9, 8, 12, 14, 3, 5}}.verify();
  Model<8, 37, 18>{{15, 13, 10, 5, 6, 8, 2, 17, 11, 9, 18, 14, 16, 3, 4, 7, 1, 12}}.verify();
  Model<8, 37, 18>{{7, 2, 12, 5, 3, 15, 11, 9, 18, 8, 6, 16, 17, 1, 13, 14, 10, 4}}.verify();
}
