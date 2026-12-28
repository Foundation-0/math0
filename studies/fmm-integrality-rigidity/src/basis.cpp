// Exact shears, dyadic diagonal gauges and codimension-one restrictions.
#include <bits/stdc++.h>
using namespace std;
using D = array<int, 3>;
using V = vector<int>;
using T = array<V, 3>;
using S = vector<T>;
int content(const V &x) {
  int g = 0;
  for (int v : x)
    g = gcd(g, v);
  return g;
}
void dump(const S &s, D d, string path, string ring, int den) {
  ofstream f(path);
  f << "{\"ring\":\"" << ring << "\",\"shape\":[" << d[0] << "," << d[1] << ","
    << d[2] << "],\"rank\":" << s.size();
  for (int k = 0; k < 3; k++) {
    f << ",\"" << "UVW"[k] << "\":[";
    bool row = false;
    for (auto &t : s) {
      f << (row ? ",[" : "[");
      row = true;
      bool col = false;
      for (int x : t[k]) {
        if (col)
          f << ",";
        col = true;
        if (x % den)
          f << "\"" << x << "/" << den << "\"";
        else
          f << x / den;
      }
      f << "]";
    }
    f << "]";
  }
  f << "}\n";
}
long penalty(int x, int den) {
  int e = max(abs(x) - den, 0);
  return 400L * (e * e + (x % den != 0)) + int(x != 0);
}
long score(const S &s, int den) {
  long total = 0;
  for (auto &t : s)
    for (auto &v : t)
      for (int x : v)
        total += penalty(x, den);
  return total;
}
void gauge(S seed, D d, int den, string name, string dest, int steps) {
  S best = seed, cur = seed;
  long start = score(seed, den), low = start, now = start;
  mt19937 rng(14235);
  int accepted = 0;
  for (int z = 0; z < steps; z++) {
    if (z % 4096 == 0) {
      cur = (z % 12288 ? best : seed);
      now = score(cur, den);
    }
    int a = rng() % 3, b = (a + 2) % 3, i = rng() % d[a],
        j = (i + 1 + rng() % (d[a] - 1)) % d[a], h = rng() % 2 ? 1 : -1;
    long delta = 0;
    bool valid = true;
    for (auto &t : cur) {
      for (int k = 0; k < d[(a + 1) % 3]; k++) {
        int w = d[(a + 1) % 3], v = t[a][i * w + k],
            u = v + h * t[a][j * w + k];
        valid &= abs(u) <= 64;
        delta += penalty(u, den) - penalty(v, den);
      }
      for (int k = 0; k < d[b]; k++) {
        int v = t[b][k * d[a] + j], u = v - h * t[b][k * d[a] + i];
        valid &= abs(u) <= 64;
        delta += penalty(u, den) - penalty(v, den);
      }
    }
    int temp = 1 + ((4095 - z % 4096) / 512) * 100;
    if (!valid ||
        (delta > 0 && long(rng() % 1000000) * (temp + delta) > 1000000L * temp))
      continue;
    for (auto &t : cur) {
      for (int k = 0; k < d[(a + 1) % 3]; k++) {
        int w = d[(a + 1) % 3];
        t[a][i * w + k] += h * t[a][j * w + k];
      }
      for (int k = 0; k < d[b]; k++)
        t[b][k * d[a] + j] -= h * t[b][k * d[a] + i];
    }
    now += delta;
    accepted++;
    if (now < low) {
      best = cur;
      low = now;
    }
  }
  if (score(best, den) != low)
    throw runtime_error("score drift");
  dump(best, d, dest + "/" + name + "_shear.json",
       den == 1 ? (all_of(best.begin(), best.end(),
                          [](const T &t) {
                            for (auto &v : t)
                              for (int x : v)
                                if (abs(x) > 1)
                                  return false;
                            return true;
                          })
                       ? "ZT"
                       : "Z")
                : "Q",
       den);
  int ndiag = 0, least = seed.size();
  if (d == D{4, 4, 4} && den > 1) {
    for (int id = 0; id < 19683; id++) {
      int code = id, e[3][4] = {};
      for (int a = 0; a < 3; a++)
        for (int j = 1; j < 4; j++) {
          e[a][j] = code % 3 - 1;
          code /= 3;
        }
      int bad = 0;
      for (auto &t : seed) {
        long g = 1;
        for (int a = 0; a < 3; a++) {
          int c = 0;
          for (int j = 0; j < 16; j++)
            c = gcd(c,
                    t[a][j] * (1 << (2 + e[a][j / 4] - e[(a + 1) % 3][j % 4])));
          g *= c;
        }
        bad += g % (64 * den * den * den) != 0;
      }
      ndiag++;
      least = min(bad, least);
    }
  }
  cout << name << "," << steps << "," << accepted << "," << start << "," << low
       << "," << ndiag << "," << (ndiag ? least : -1) << "\n";
}
vector<V> lines(int n) {
  vector<V> ans;
  for (int i = 0; i < n; i++) {
    V x(n);
    x[i] = 1;
    ans.push_back(x);
    for (int j = i + 1; j < n; j++)
      for (int sign : {1, -1}) {
        x[j] = sign;
        ans.push_back(x);
        x[j] = 0;
      }
  }
  return ans;
}
void restrict_axis(const S &s, D d, int a, string name, string dest) {
  int n = d[a], b = (a + 2) % 3, l = d[b], r = d[(a + 1) % 3];
  int tested = 0, tern = 0, low = INT_MAX, raw = INT_MAX, oblique = 0;
  S best;
  for (auto &x : lines(n))
    for (auto &y : lines(n)) {
      int dot = inner_product(x.begin(), x.end(), y.begin(), 0);
      if (abs(dot) != 1)
        continue;
      int pivot = find(x.begin(), x.end(), 1) - x.begin();
      S next;
      bool legal = true;
      for (auto &t : s) {
        T u;
        // E^t U and W Pi^t, where Pi=R(I-y x^t/dot).
        for (int j = 0; j < n; j++)
          if (j != pivot)
            for (int k = 0; k < r; k++)
              u[a].push_back(t[a][j * r + k] - x[j] * t[a][pivot * r + k]);
        if (!content(u[a]))
          continue;
        for (int k = 0; k < l; k++) {
          int v = inner_product(x.begin(), x.end(), t[b].begin() + k * n, 0);
          for (int j = 0; j < n; j++)
            if (j != pivot)
              u[b].push_back(t[b][k * n + j] - y[j] * v * dot);
        }
        if (!content(u[b]))
          continue;
        for (int m : {a, b})
          for (int v : u[m])
            legal &= abs(v) <= 1;
        u[(a + 1) % 3] = t[(a + 1) % 3];
        next.push_back(move(u));
      }
      tested++;
      oblique += x != y;
      raw = min(raw, int(next.size()));
      if (!legal)
        continue;
      tern++;
      // Merge terms with equal or opposite factors in two modes.
      for (size_t i = 0; i < next.size(); i++)
        for (size_t j = i + 1; j < next.size();) {
          bool merged = false;
          for (int k = 0; k < 3 && !merged; k++) {
            int h = 1;
            for (int m : {(k + 1) % 3, (k + 2) % 3}) {
              auto &v = next[i][m], &w = next[j][m];
              if (v == w)
                continue;
              if (equal(v.begin(), v.end(), w.begin(),
                        [](int x, int y) { return x == -y; }))
                h = -h;
              else {
                h = 0;
                break;
              }
            }
            if (!h)
              continue;
            V z = next[i][k];
            bool ok = true;
            for (size_t q = 0; q < z.size(); q++) {
              z[q] += h * next[j][k][q];
              ok &= abs(z[q]) <= 1;
            }
            if (!ok)
              continue;
            next[i][k] = z;
            next.erase(next.begin() + j);
            merged = true;
          }
          if (!merged)
            j++;
        }
      erase_if(next, [](const T &t) {
        return any_of(t.begin(), t.end(),
                      [](const V &v) { return !content(v); });
      });
      if (int(next.size()) < low) {
        low = next.size();
        best = next;
      }
    }
  d[a]--;
  if (!best.empty())
    dump(best, d, dest + "/" + name + "_" + to_string(a) + ".json", "ZT", 1);
  cout << name << "," << a << "," << d[0] << d[1] << d[2] << "," << tested
       << "," << oblique << "," << raw << "," << tern << "," << low << "\n";
}
int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  D d;
  int rank, den;
  if (!(cin >> d[0] >> d[1] >> d[2] >> rank >> den) || rank < 1 || rank > 100 ||
      den < 1 || den > 4)
    return 2;
  for (int i : d)
    if (i < 2 || i > 8)
      return 2;
  S s(rank);
  for (auto &t : s)
    for (int k = 0; k < 3; k++) {
      t[k].resize(d[k] * d[(k + 1) % 3]);
      for (int &x : t[k])
        if (!(cin >> x) || abs(x) > 64)
          return 2;
    }
  if (string(argv[1]) == "gauge")
    gauge(s, d, den, argv[2], argv[3], stoi(argv[4]));
  else {
    int axis = stoi(argv[4]);
    if (axis < 0 || axis >= 3 || den != 1)
      return 2;
    restrict_axis(s, d, axis, argv[2], argv[3]);
  }
}
