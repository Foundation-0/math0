// Plant five cosets of order five. Two congruence pairs per sheet table.
#define SIX_ORBITS
#include "search.cpp"
int main() {
  mt19937 rng(286845U);
  constexpr int m = 37, p = 5*m;
  for (int t = 0; t < 6; t++) {
    Cost best{1,0,0};
    vector<int> sol;
    int kept = 0;
    for (int it = 0; it < 10000; it++) {
      vector<int> a(6);
      for (int &x : a) x = rng()%p;
      auto fix = [&](int i, int v) { a[i] = (v%m+m)%m + (1+rng()%4)*m; };
      switch (t) {
        case 0: fix(0,a[4]-a[5]); fix(2,-a[4]-a[5]); break;
        case 1: fix(1,a[4]+3*a[5]); fix(2,a[4]+a[5]); break;
        case 2: fix(0,-a[2]-a[3]); fix(1,2*a[2]-a[4]); break;
        case 3: fix(0,-3*a[2]-a[3]); fix(1,-a[4]); break;
        case 4: fix(0,a[1]-2*a[2]-a[5]); fix(3,-a[4]); break;
        case 5: fix(0,a[2]-a[3]-a[4]); fix(1,a[2]+a[3]+a[4]+a[5]); break;
      }
      auto L = double_cover(6,p,t/2,a);
      auto score = evaluate(L);
      if (score[0]) continue;
      ++kept;
      if (score < best) {
        check_pairs(L);
        best = score;
        sol = a;
      }
    }
    if (sol.empty()) return 2;
    cout << t << " " << kept << " " << best[1] << " " << best[2];
    for (int x : sol) cout << " " << x;
    cout << endl;
  }
}
