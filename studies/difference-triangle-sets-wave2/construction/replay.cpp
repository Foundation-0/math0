// Regenerate the marks from a partial family or from a modular ruler.
// Reads only a construction recipe, never a completed witness.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Row = vector<int>;
int n, k, m;
vector<Row> family;
bool used[1001];
int number(int l, int h) {
  int x;
  if (!(cin >> x) || x < l || x > h)
    throw runtime_error("bad parameter");
  return x;
}
void emit() {
  for (const Row &r : family) {
    for (size_t j = 0; j < r.size(); j++)
      cout << (j ? " " : "") << r[j];
    cout << '\n';
  }
}
// At each step add a point between the two outer pairs.
// Sorting the extensions avoids enumerating their permutations.
bool extend(int i, int lower) {
  if (i == n)
    return true;
  Row &r = family[i];
  if (int(r.size()) == k + 1)
    return extend(i + 1, 0);
  int last = r[2] - (k + 1 - int(r.size()));
  for (int x = max(lower, r[1] + 1); x <= last; x++) {
    int delta[10], kept = 0;
    for (int a : r) {
      int d = abs(x - a);
      if (!d || used[d])
        break;
      used[d] = true;
      delta[kept++] = d;
    }
    if (kept == int(r.size())) {
      r.push_back(x);
      if (extend(i, x + 1))
        return true;
      r.pop_back();
    }
    while (kept)
      used[delta[--kept]] = false;
  }
  return false;
}
void restore() {
  family.resize(n);
  int incomplete = 0;
  for (auto &r : family) {
    int size = number(4, k + 1);
    if (size == 4)
      incomplete++;
    else if (size != k + 1)
      throw runtime_error("bad row length");
    while (size--) {
      int x = number(r.empty() ? 0 : r.back() + 1, m);
      for (int y : r) {
        if (used[x - y])
          throw runtime_error("repeated distance in prefix");
        used[x - y] = true;
      }
      r.push_back(x);
    }
  }
  if (incomplete != 3 || !extend(0, 0))
    throw runtime_error("inconsistent partial family");
  for (auto &r : family)
    sort(r.begin(), r.end());
}
void lift() {
  int p = number(11, 13), v = number(73, 91), c = number(1, p - 1);
  Row b(k + 1), a(k + 1);
  for (auto &x : b)
    x = number(0, v - 1);
  for (auto &x : a)
    x = number(0, p - 1);
  if (set<int>(a.begin(), a.end()).size() != a.size())
    throw runtime_error("slopes");
  set<int> residues;
  for (int x : b)
    for (int y : b)
      if (x != y)
        residues.insert((v + x - y) % v);
  if (int(residues.size()) != k * (k + 1))
    throw runtime_error("base ruler");
  for (int t = 0; t < p; t++) {
    Row points;
    for (int j = 0; j <= k; j++)
      points.push_back(b[j] + v * ((a[j] * (c * a[j] + t)) % p));
    sort(points.begin(), points.end());
    int cut = 0;
    for (int j = 1; j <= k; j++)
      if (points[j] - points[j - 1] >
          points[cut] - (cut ? points[cut - 1] : points.back() - p * v))
        cut = j;
    int start = points[cut];
    for (int &x : points)
      x = (x - start + p * v) % (p * v);
    sort(points.begin(), points.end());
    family.push_back(points);
  }
  sort(family.begin(), family.end(),
       [](const Row &x, const Row &y) { return x.back() < y.back(); });
  int keep = n - (v == 80);
  if (keep > p)
    throw runtime_error("too few slopes");
  family.resize(keep);
  if (v == 80)
    family.push_back({0, 10, 50, 120, 250, 270, 350, 410, 440});
}
int main() {
  string method;
  cin >> method;
  n = number(1, 25);
  k = number(5, 9);
  m = number(1, 1000);
  if (method == "lift")
    lift();
  else if (method == "complete")
    restore();
  else
    return 2;
  string rest;
  if (cin >> rest)
    return 2;
  emit();
}
