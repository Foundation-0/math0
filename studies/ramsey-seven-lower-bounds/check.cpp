// Empirical certificate: ordered recursion on common neighbourhood masks.
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

struct Problem {
  string id;
  int n;
  vector<string> avoid;
};
const vector<Problem> problems = {{"j58", 66, {"J5", "J8"}},
                                  {"j67", 66, {"J6", "J7"}},
                                  {"k8", 70, {"J5", "K8", "J9"}},
                                  {"k9", 75, {"J5", "K9"}},
                                  {"square", 52, {"K4", "K4", "B22"}},
                                  {"double", 87, {"B22", "B22", "K4", "K4"}},
                                  {"pair", 19, {"B23", "B23", "B23"}},
                                  {"triple", 31, {"B33", "B33", "B33"}}};
using Mask = bitset<87>;
struct Test {
  array<Mask, 87> a{};
  unsigned long long total = 0;
  int high = 0, threshold;
  bool clique;
  void dfs(int need, Mask rest, Mask common) {
    if (!need) {
      int z = common.count();
      high = max(high, z);
      ++total;
      if (z >= threshold)
        throw runtime_error("forbidden");
      return;
    }
    while (int(rest.count()) >= need) {
      int x = rest._Find_first();
      rest.reset(x);
      dfs(need - 1, clique ? rest & a[x] : rest, common & a[x]);
    }
  }
};

void check(const Problem &p, string path) {
  ifstream in(path, ios::binary);
  if (!in)
    throw runtime_error("input");
  int nc = p.id == "k8" ? 2 : int(p.avoid.size());
  vector<string> grid(p.n, string(p.n, ' '));
  for (int i = 0; i < p.n; i++) {
    for (int j = 0; j < p.n; j++) {
      char c = char(in.get());
      if ((i == j ? c != 'x' : c < '0' || c >= '0' + nc) ||
          (i > j && c != grid[j][i]))
        throw runtime_error("format");
      grid[i][j] = c;
    }
    if (in.get() != '\n')
      throw runtime_error("format");
  }
  if (in.get() != EOF || in.bad())
    throw runtime_error("format");
  int slot = 0;
  for (auto tag : p.avoid) {
    int color = min(slot++, nc - 1);
    Test t;
    t.clique = tag[0] != 'B';
    t.threshold = t.clique ? (tag[0] == 'J' ? 2 : 1) : tag[2] - '0';
    int size = tag[1] - '0' - (t.clique ? t.threshold : 0);
    Mask all;
    for (int i = 0; i < p.n; i++) {
      all.set(i);
      for (int j = 0; j < p.n; j++)
        if (grid[i][j] == '0' + color)
          t.a[i].set(j);
    }
    t.dfs(size, all, all);
    cout << p.id << " " << p.n << " " << color << " " << tag << " " << t.total
         << " " << t.high << "\n";
  }
}
int main(int argc, char **argv) {
  try {
    if (argc == 1) {
      for (const auto &p : problems)
        check(p, p.id + ".txt");
      return 0;
    }
    if (argc == 3)
      for (const auto &p : problems)
        if (p.id == argv[1]) {
          check(p, argv[2]);
          return 0;
        }
    return 2;
  } catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
  }
}
