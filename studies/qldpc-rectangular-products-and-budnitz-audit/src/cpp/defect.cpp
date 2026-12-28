#define CUSTOM_SOLVER
#define LARGE_SOLVER
#include "distance.cpp"

// A character of order 31 supplies five extra dependencies.
// Lift all residue classes for the other factor, until the first sharp example.
int main(int argc, char** argv) {
  if(argc!=2) return 2;
  const int factor=stoi(argv[1]);
  if(factor<3 || factor>5) return 2;
  w = 6;
  p = 31*factor;
  for (int i = 1; i <= (factor==3?80:factor==4?255:312); i++) {
    if (factor == 3) {
      // Retain the sign with leading nonzero ternary digit one.
      int head = i;
      while (head >= 3) head /= 3;
      if (head == 2) continue;
    }
    int t = i;
    int a[4] = {25, 23, 1, 18};
    for (int &x : a) {
      int target = t % factor;
      while(x%factor!=target)x+=31;
      t /= factor;
    }
    if(factor==4 && ((a[0]|a[1]|a[2]|a[3])&1)==0)continue;
    build(a[0], a[1], a[2], a[3]);
    int k = check();
    assert(k == 2*p+10);
    set<pair<int, int>> met;
    bool linear = true;
    vector<vector<int>> col(n);
    for (int j = 0; j < m; j++)
      for (int q : X[j])
        col[q].push_back(j);
    for (auto &r : col)
      for (int u : r)
        for (int v : r)
          if (u < v && !met.emplace(u, v).second)
            linear = false;
    if (!linear)
      continue;
    auto s = make_unique<Solver>();
    bool ok = s->run(22);
    cout << i;
    for (int x : a)
      cout << " " << x;
    cout << " " << s->nodes << " " << (ok ? s->best : -1);
    if (ok)
      for (int j = 0; j < n; ++j)
        if (s->answer[j])
          cout << " " << j;
    cout << endl;
    if (!ok)
      return 0;
  }
}
