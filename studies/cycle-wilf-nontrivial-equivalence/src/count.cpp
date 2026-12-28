// Count the permutations of 0..n-1 that avoid each of the two patterns, for one choice of p[0].
// Containment is tested from the definition on every set of six entries. The bijection is not used.
// Usage: ./count n first     Output: permutations seen, avoiders of sigma, avoiders of tau.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>

int main(int argc, char** argv) {
  if (argc != 3) return 2;
  const int n = std::atoi(argv[1]), first = std::atoi(argv[2]);
  if (n < 6 || n > 13 || first < 0 || first >= n) return 2;
  const int sigma[6] = {0, 2, 3, 5, 1, 4}, tau[6] = {0, 2, 5, 1, 3, 4};
  std::vector<int> p(n), sets;
  for (int i = 0; i < n; i++) p[i] = i;
  for (int m = 0; m < (1 << n); m++)
    if (__builtin_popcount(m) == 6) sets.push_back(m);
  std::swap(p[0], p[first]);
  std::sort(p.begin() + 1, p.end());
  long seen = 0, avoid_sigma = 0, avoid_tau = 0;
  do {
    bool has_sigma = false, has_tau = false;
    for (int m : sets) {
      int kept[6], rank[16], c = 0;
      for (int i = 0; i < n; i++)
        if (m >> i & 1) { rank[i] = c; kept[c++] = i; }
      bool s = !has_sigma, t = !has_tau;
      for (int i = 0; i < 6 && (s || t); i++) {
        int q = p[kept[i]];
        while (!(m >> q & 1)) q = p[q];  // skip deleted entries
        if (rank[q] != sigma[i]) s = false;
        if (rank[q] != tau[i]) t = false;
      }
      has_sigma |= s;
      has_tau |= t;
      if (has_sigma && has_tau) break;
    }
    seen++;
    avoid_sigma += !has_sigma;
    avoid_tau += !has_tau;
  } while (std::next_permutation(p.begin() + 1, p.end()));
  std::printf("%ld %ld %ld\n", seen, avoid_sigma, avoid_tau);
}
