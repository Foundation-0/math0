// A translation takes any selected vertex to 0. Multiplication by a
// nonsquare exchanges colours. Maxima therefore require only red sets at 0.
#include <algorithm>
#include <bitset>
#include <iostream>
using namespace std;
using Mask = bitset<128>;
Mask g[128];
int p;
int peak(Mask a, int start, int need) {
  if (!need)
    return a.count();
  int best = 0;
  for (int i = start; i <= p - need; i++) {
    Mask b = a & g[i];
    if ((int)b.count() > best)
      best = max(best, peak(b, i + 1, need - 1));
  }
  return best;
}
int omega(Mask a) {
  int best = 0;
  while ((int)a.count() > best) {
    int i = a._Find_first();
    a.reset(i);
    best = max(best, 1 + omega(a & g[i]));
  }
  return best;
}
int main() {
  cout << "prime omega pair triple four five\n";
  for (p = 5; p < 128; p += 4) {
    bool prime = true;
    for (int i = 2; i * i <= p; i++)
      if (p % i == 0)
        prime = false;
    if (!prime)
      continue;
    for (int i = 0; i < p; i++) {
      g[i].reset();
      for (int x = 1; x < p; x++)
        g[i].set((i + x * x) % p);
    }
    cout << p << " " << 1 + omega(g[0]);
    for (int s = 2; s <= 5; s++)
      cout << " " << peak(g[0], 1, s - 1);
    cout << "\n";
  }
}
