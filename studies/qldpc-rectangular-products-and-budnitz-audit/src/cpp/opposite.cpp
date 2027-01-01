// Re-run the exclusion in the X sector with reversed check order.
// Read two length-fixed lists of supports, independently from the polynomial constructor.
#define LARGE_SOLVER
#define CUSTOM_SOLVER
#include "distance.cpp"

int main() {
  int k, d;
  if (!(cin >> n >> k >> w >> p >> d) || w != 8 || n != 16 * p || p < 1 || n > N || d != 26)
    return 1;
  m = 6 * p;
  for (H *mat : {&Z, &X}) {
    for (int i = 0; i < m; i++) {
      vector<int> r(w);
      for (int &j : r)
        if (!(cin >> j) || j < 0 || j >= n)
          return 1;
      assert(set<int>(r.begin(), r.end()).size() == size_t(w));
      sort(r.rbegin(), r.rend());
      mat->push_back(r);
    }
    set<vector<int>> rows(mat->begin(), mat->end());
    vector<int> counts(n);
    for (auto r : *mat) {
      for (auto &j : r) {
        ++counts[j];
        j = (j / p) * p + (j + 1) % p;
      }
      sort(r.rbegin(), r.rend());
      assert(rows.count(r));
    }
    for (int x : counts)
      assert(x == 3);
    reverse(mat->begin(), mat->end());
  }
  string extra;
  if (cin >> extra)
    return 1;
  assert(check() == k);
  auto solver = make_unique<Solver>();
  assert(!solver->run(24, 0, n / p));
  cout << n << " " << k << " X 24 " << solver->nodes << " " << solver->leaves << endl;
}
