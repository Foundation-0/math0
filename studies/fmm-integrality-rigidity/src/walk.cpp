// A sign mask pair stores one row. Bits never overlap in a valid state.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using Bits = uint64_t;
struct Row {
  Bits p = 0, n = 0;
  int weight() const { return popcount(p | n); }
  int at(int j) const { return int(p >> j & 1) - int(n >> j & 1); }
  Row neg() const { return {n, p}; }
  bool operator==(const Row &) const = default;
  void put(int j, int x) {
    if (abs(x) > 1)
      throw runtime_error("not ternary");
    if (x)
      (x > 0 ? p : n) |= Bits(1) << j;
  }
};
using Term = array<Row, 3>;
using State = vector<Term>;
using Dims = array<int, 3>;
bool combine(Row &z, Row a, Row b) {
  if ((a.p & b.p) | (a.n & b.n))
    return false;
  z = {(a.p | b.p) & ~(a.n | b.n), (a.n | b.n) & ~(a.p | b.p)};
  return true;
}
int mass(Term t) { return t[0].weight() + t[1].weight() + t[2].weight(); }
bool dead(Term t) { return t[0] == Row{} || t[1] == Row{} || t[2] == Row{}; }
int cost(const State &v) {
  int c = 0;
  for (auto &x : v)
    c += mass(x);
  return c;
}
void output(ostream &o, Dims d, const State &s) {
  o << "{\"shape\":[" << d[0] << "," << d[1] << "," << d[2]
    << "],\"rank\":" << s.size() << ",\"ring\":\"ZT\"";
  for (int a = 0; a < 3; a++) {
    o << ",\"" << "UVW"[a] << "\":[";
    for (int r = 0; r < int(s.size()); r++) {
      o << (r ? ",[" : "[");
      for (int i = 0; i < d[a] * d[(a + 1) % 3]; i++)
        o << (i ? "," : "") << s[r][a].at(i);
      o << "]";
    }
    o << "]";
  }
  o << "}\n";
}
// Sort mode weights per term. This deliberately coarse archive key identifies
// all six transpose/rotation images, row permutations and term permutations.
Bits signature(const State &s) {
  Bits key = 0;
  for (auto t : s) {
    array<int, 3> a = {t[0].weight(), t[1].weight(), t[2].weight()};
    sort(a.begin(), a.end());
    Bits x = a[0] + 67 * (a[1] + 67 * a[2]);
    x = (x ^ (x >> 13)) * 0xbf58476d1ce4e5b9ULL;
    key += x ^ (x >> 31);
  }
  return key;
}
struct Walk {
  Dims d;
  State s, best;
  mt19937_64 rng;
  int pick(int n) { return rng() % n; }
  long flips = 0, plus = 0, splits = 0, merges = 0, zeros = 0, shears = 0,
       restarts = 0, visits = 0;
  int prev = -1, cap;
  map<Bits, State> archive;
  Walk(Dims dims, State seed, int id)
      : d(dims), s(seed), best(seed), rng(78931 + id),
        cap(seed.size() + 1 + id % 3) {}
  bool update(int i, int j, int k, bool add) {
    auto x = s[i], y = s[j];
    int a = (k + 1) % 3, b = (k + 2) % 3;
    if (pick(2))
      swap(a, b);
    if (add ? pick(2) : x[k] != y[k]) {
      y[k] = y[k].neg();
      y[b] = y[b].neg();
    }
    if (!add && x[k] != y[k])
      return false;
    int code = min(i, j) * 256 + max(i, j);
    if (!add && code == prev && pick(64))
      return false;
    // ABC + DEF = (A-D)BC + D(E+B)F + DB(C-F).
    if (pick(2)) {
      x[a] = x[a].neg();
      x[b] = x[b].neg();
    }
    Term z = x;
    z[k] = y[k];
    if (!combine(x[k], x[k], y[k].neg()) || !combine(y[a], y[a], x[a]) ||
        !combine(z[b], x[b], y[b].neg()))
      return false;
    if (add && (dead(x) || dead(y) || dead(z)))
      return false;
    bool reduce = dead(y) || dead(z);
    if (!add && !reduce && mass(y) + mass(z) > mass(s[i]) + mass(s[j]) &&
        pick(4))
      return false;
    s[i] = z;
    s[j] = y;
    if (add) {
      s.push_back(x);
      plus++;
    } else if (reduce) {
      merges++;
      zeros += dead(y) + dead(z);
      erase_if(s, dead);
    } else
      flips++;
    prev = reduce ? -1 : code;
    return true;
  }
  bool split() {
    int i = pick(s.size()), a = pick(3);
    Row x = s[i][a];
    if (x.weight() < 2)
      return false;
    Bits mask = rng();
    Row y = {x.p & mask, x.n & mask};
    if (!y.weight() || y == x)
      return false;
    s.push_back(s[i]);
    s.back()[a] = y;
    s[i][a] = {x.p & ~mask, x.n & ~mask};
    splits++;
    return true;
  }
  void shear() {
    int a = pick(3), b = (a + 2) % 3, m = d[a], i = pick(m), j = pick(m),
        h = pick(2) ? 1 : -1;
    if (i == j)
      return;
    State v = s;
    for (auto &t : v) {
      for (int k : {a, b}) {
        Row r;
        for (int u = 0; u < d[k]; u++)
          for (int w = 0; w < d[(k + 1) % 3]; w++) {
            int l = d[(k + 1) % 3], ix = u * l + w, x = t[k].at(ix);
            if (k == a && u == i)
              x += h * t[k].at(j * l + w);
            if (k == b && w == j)
              x -= h * t[k].at(u * l + i);
            if (abs(x) > 1)
              return;
            r.put(ix, x);
          }
        t[k] = r;
      }
    }
    if (cost(v) <= cost(s) || !pick(30)) {
      s.swap(v);
      shears++;
    }
  }
  void run(int steps) {
    archive[signature(s)] = s;
    for (int step = 0; step < steps; step++) {
      if (step % 256 == 0) {
        shear();
        if (archive.size() < 96 && s.size() <= best.size() + 1)
          archive.try_emplace(signature(s), s);
        if (s.size() == best.size() && cost(s) < cost(best))
          best = s;
      }
      if (step % 1024 == 1023 && s.size() > best.size()) {
        s = pick(3) ? best
                    : next(archive.begin(), pick(archive.size()))->second;
        prev = -1;
        restarts++;
      }
      int n = s.size();
      visits += n == int(best.size());
      bool done = false;
      if (n == cap || pick(55)) {
        for (int attempt = 0; attempt < 9 && !done; attempt++) {
          int i = pick(n), k = pick(3), j = pick(n);
          auto r = s[i][k];
          for (int z = 0; z < n; z++, j = (j + 1 == n ? 0 : j + 1)) {
            if (i != j && (s[j][k] == r || s[j][k] == r.neg()) &&
                update(i, j, k, false)) {
              done = true;
              break;
            }
          }
        }
      }
      if (!done && n < cap) {
        if (!pick(5))
          done = split();
        for (int z = 0; z < 12 && !done; z++) {
          int i = pick(n), j = pick(n);
          if (i != j)
            done = update(i, j, pick(3), true);
        }
      }
      if (s.size() < best.size()) {
        best = s;
        if (d != Dims{4, 4, 4} || best.size() < 49)
          break;
        cap = int(best.size()) + 2;
        archive.clear();
        archive[signature(best)] = best;
      }
    }
  }
};
int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  int steps = stoi(argv[1]), islands = stoi(argv[2]);
  Dims d;
  int r;
  if (!(cin >> d[0] >> d[1] >> d[2] >> r) || r < 2 || r > 240)
    return 2;
  State init(r);
  for (auto &t : init)
    for (int a = 0; a < 3; a++) {
      int w = d[a] * d[(a + 1) % 3];
      if (w > 64 || w < 1)
        return 2;
      for (int i = 0; i < w; i++) {
        int v;
        if (!(cin >> v))
          return 2;
        t[a].put(i, v);
      }
    }
#pragma omp parallel for num_threads(4) schedule(dynamic) ordered
  for (int id = 0; id < islands; id++) {
    Walk w(d, init, id);
    w.run(steps);
#pragma omp ordered
    {
      cout << argv[3] << "," << id << "," << steps << "," << r << ","
           << w.best.size() << "," << w.visits << "," << w.flips << ","
           << w.plus << "," << w.splits << "," << w.merges << "," << w.zeros
           << "," << w.shears << "," << w.restarts << "," << w.archive.size()
           << "," << cost(w.best) << "\n"
           << flush;
      ofstream out(string(argv[4]) + "/" + argv[3] + "_" + to_string(id) +
                   ".json");
      output(out, d, w.best);
      ofstream tail(string(argv[4]) + "/" + argv[3] + "_" + to_string(id) +
                    "_tail.json");
      output(tail, d, w.s);
    }
  }
}
