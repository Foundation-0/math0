// Bound a one-colour neighbourhood that misses at least one member of
// every saturated small side. For side five we only test the majority
// threshold.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
U bit(int x) { return U(1) << x; }
int countBits(U s) { return __builtin_popcountll(s); }
int take(U &s) {
  int x = __builtin_ctzll(s);
  s &= s - 1;
  return x;
}
int n, side, t, record, tight, maximum;
U a[64];
vector<U> last;
int indexOf(U m) {
  int i = 0;
  while (m)
    i = i * n + take(m);
  return i;
}
void sides(U avail, U chosen, U common, int r) {
  if (!r) {
    maximum = max(maximum, countBits(common));
    if (countBits(common) == t - 1) {
      ++tight;
      U rest = chosen;
      while (rest) {
        int i = take(rest);
        last[indexOf(chosen ^ bit(i))] |= bit(i);
      }
    }
    return;
  }
  while (countBits(avail) >= r) {
    int i = take(avail);
    sides(avail, chosen | bit(i), common & a[i], r - 1);
  }
}
U block(U prior, U sub, int r) {
  if (!r)
    return last[indexOf(sub)];
  U m = 0;
  while (countBits(prior) >= r) {
    int i = take(prior);
    m |= block(prior, sub | bit(i), r - 1);
  }
  return m;
}
void visit(U prior, U avail, int size) {
  record = max(record, size);
  while (size + countBits(avail) > record) {
    int i = take(avail);
    // Rotate an assumed majority set to start at a minimum of the
    // cumulative sum (+1 for members and -1 otherwise). Every nonempty
    // prefix can be taken to have positive sum by using the last minimum.
    if (side == 5 && i >= 2 * size)
      return;
    visit(prior | bit(i), avail & ~block(prior, bit(i), side - 2), size + 1);
  }
}
int main() {
  while (cin >> n >> side >> t) {
    int entries = 1;
    for (int i = 1; i < side; i++)
      entries *= n;
    last.assign(entries, 0);
    maximum = tight = record = 0;
    for (int i = 0; i < n; i++) {
      a[i] = 0;
      for (int j = 1; j < n; j++)
        a[i] |= bit((i + j * j) % n);
    }
    sides(bit(n) - 1, 0, bit(n) - 1, side);
    if (side == 5)
      record = n / 2;
    visit(1, bit(n) - 2, 1);
    cout << n << " " << side << " " << t << " " << maximum << " " << tight
         << (side == 5 ? " bound " : " maximum ") << record << endl;
    if (side == 5 && record > n / 2)
      return 1;
  }
}
