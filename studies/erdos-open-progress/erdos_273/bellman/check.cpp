// Mod-12 conditioning and distortion exclusions for Erdos 273.
// Run exactly one of "finite" or "smooth". Smooth also requires tail.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using ll = long long;
using i128 = __int128;
constexpr ll SCALE = 1000000000000LL;
using Weights = array<ll, 4>;
using Pair = pair<int, ll>;
struct Term {
  int d, h;
  ll w;
  bool operator<(const Term &b) const {
    return tie(d, h, w) < tie(b.d, b.h, b.w);
  }
};
using Terms = vector<Term>;
using Key = pair<Terms, Weights>;
using Answer = array<i128, 3>;
map<Key, Answer> cache;
vector<int> least;
map<int, Pair> retention;
int factors[4] = {2, 4, 6, 12};
ll target;
ll visits;
Pair rate(int q) {
  if (retention.count(q))
    return retention[q];
  return {q - q * 4 / 5, q};
}
i128 up(i128 n, i128 d) {
  if (n < 0 || d <= 0)
    throw runtime_error("up");
  return (n + d - 1) / d;
}
const vector<int> modelA{2, 6, 10, 3, 9, 5};
using Capacity = array<int, 5>;
array<vector<Capacity>, 3> caps;
void check_prefix() {
  array<set<Capacity>, 3> sup;
  for (int a6 = 0; a6 < 6; a6++)
    for (int a12 = 0; a12 < 12; a12++) {
      vector<int> rows;
      for (int i = 0; i < 12; i++)
        if (i % 4 && i % 6 != a6 && i != a12)
          rows.push_back(i);
      if (rows.size() < 6)
        throw runtime_error("overcoverage");
      int evens =
          count_if(rows.begin(), rows.end(), [](int x) { return x % 2 == 0; });
      int branch = rows.size() > 6 ? 2 : evens == 3 ? 0 : 1;
      if (branch == 0) {
        // Verify all relevant congruence relations are preserved by a
        // relabelling.
        bool found = false;
        auto test = rows;
        do {
          bool ok = true;
          for (int h : factors)
            for (int i = 0; i < 6; i++)
              for (int j = 0; j < i; j++)
                if ((test[i] % h == test[j] % h) !=
                    (modelA[i] % h == modelA[j] % h))
                  ok = false;
          if (ok) {
            found = true;
            break;
          }
        } while (next_permutation(test.begin(), test.end()));
        if (!found)
          throw runtime_error("case A");
      }
      for (int mask = 0; mask < (1 << (int)rows.size()); mask++) {
        Capacity row{};
        for (int i = 0; i < 4; i++) {
          int cnt[12] = {};
          for (int j = 0; j < (int)rows.size(); j++)
            if ((mask >> j) & 1)
              row[i] = max(row[i], ++cnt[rows[j] % factors[i]]);
        }
        row[4] = -popcount(unsigned(mask));
        sup[branch].insert(row);
      }
    }
  for (int i = 0; i < 3; i++) {
    if (sup[i].empty())
      throw runtime_error("empty case");
    for (auto &x : sup[i]) {
      bool dominated = false;
      for (auto &y : sup[i])
        if (x != y) {
          bool better = true;
          for (int j = 0; j < 5; j++)
            if (x[j] > y[j])
              better = false;
          dominated |= better;
        }
      if (!dominated)
        caps[i].push_back(x);
    }
  }
}

int group(int d) {
  for (int i = 0; i < 4; i++)
    if (d == factors[i])
      return i;
  throw runtime_error("prefix");
}
// Weighted positive part after the old digit blocks have been rearranged.
Answer eval(Terms terms, Weights w) {
  visits++;
  ll total = accumulate(w.begin(), w.end(), 0LL);
  for (auto t : terms)
    total += t.w;
  if (total <= target)
    return {};
  if (terms.empty()) {
    Answer bound{};
    for (int i = 0; i < 3; i++)
      for (auto &v : caps[i]) {
        ll cost = target * v[4];
        for (int j = 0; j < 4; j++)
          cost += w[j] * v[j];
        bound[i] = max(bound[i], (i128)cost * SCALE);
      }
    return bound;
  }
  sort(terms.begin(), terms.end());
  Key key{terms, w};
  if (auto it = cache.find(key); it != cache.end())
    return it->second;
  int s = 2147483647;
  for (auto t : terms)
    s = min(s, least[t.d]);
  map<int, Terms> levels;
  Terms other;
  for (auto t : terms) {
    int power = 1;
    while (t.d % s == 0) {
      power *= s;
      t.d /= s;
    }
    if (power > 1)
      levels[power].push_back(t);
    else
      other.push_back(t);
  }
  auto [r, b] = rate(s);
  Answer val{};
  ll prev = 1;
  for (auto &[power, more] : levels) {
    auto y = eval(other, w);
    for (int i = 0; i < 3; i++)
      val[i] += prev == 1 ? up(y[i] * (power * r - b), power * r)
                          : up(y[i] * b * (power / prev - 1), power * r);
    for (auto t : more) {
      if (t.d == 1)
        w[t.h] += t.w;
      else
        other.push_back(t);
    }
    prev = power;
  }
  auto y = eval(other, w);
  for (int i = 0; i < 3; i++)
    val[i] += up(y[i] * b, prev * r);
  if (cache.size() < 2000000)
    cache[key] = val;
  return val;
}
// For q >= 29 simply include all twelve prefix residues and merge old axes.
using Scalar = vector<Pair>;
map<pair<Scalar, ll>, i128> memo;
i128 scalar(Scalar c, ll target) {
  visits++;
  ll total = 0;
  int s = 2147483647;
  for (auto [d, w] : c) {
    total += w;
    s = min(s, least[d]);
  }
  if (total <= target)
    return 0;
  if (c.empty())
    return -target * (i128)SCALE;
  if (target <= 0) {
    i128 value = -target * (i128)SCALE;
    for (auto [d, w] : c) {
      i128 term = w * (i128)SCALE;
      while (d > 1) {
        int a = least[d], k = 1;
        while (d % a == 0) {
          k *= a;
          d /= a;
        }
        auto [r, b] = rate(a);
        if (a == 2 && k <= 4)
          r = b = 1;
        term = up(term * b, k * r);
      }
      value += term;
    }
    return value;
  }
  sort(c.begin(), c.end());
  pair<Scalar, ll> key{c, target};
  if (auto it = memo.find(key); it != memo.end())
    return it->second;
  map<int, Scalar> levels;
  Scalar other;
  for (auto [d, w] : c) {
    int k = 1;
    while (d % s == 0) {
      d /= s;
      k *= s;
    }
    if (k == 1)
      other.push_back({d, w});
    else
      levels[k].push_back({d, w});
  }
  i128 sum = 0;
  ll x = 1, y = 1;
  for (auto &[k, terms] : levels) {
    auto [r, b] = rate(s);
    if (s == 2 && k <= 4)
      r = b = 1;
    auto t = scalar(other, target);
    sum += up(t * (x * k * r - y * b), y * k * r);
    x = b;
    y = k * r;
    for (auto [d, w] : terms) {
      if (d == 1)
        target -= w;
      else
        other.push_back({d, w});
    }
  }
  sum += up(scalar(other, target) * x, y);
  if (memo.size() < 1000000)
    memo.emplace(move(key), sum);
  return sum;
}
// Upper probability grid for fixed residue assignments at q=5,7,11.
constexpr ll PROB = 1000000000000000000LL;
struct State {
  ll mass;
  array<ll, 64> base;
  vector<ll> fixed;
};
i128 heavy(int q, Terms pool, ll mx, ll b, int cutoff) {
  // Here the power is still stored in t.w.
  vector<int> old;
  for (auto [s, p] : retention)
    if (s < q)
      old.push_back(s);
  vector<vector<Pair>> levels;
  vector<int> heavy;
  auto &rows = modelA;
  for (int s : old) {
    set<int> powers{1};
    for (auto t : pool) {
      int k = 1;
      while (t.d % s == 0) {
        k *= s;
        t.d /= s;
      }
      powers.insert(k);
    }
    vector<Pair> blocks;
    auto [r, v] = rate(s);
    ll x = 1, y = 1;
    int prev = 1;
    for (int k : powers)
      if (k != 1) {
        blocks.push_back(
            {prev, up(PROB * (i128)(x * k * r - y * v), y * k * r)});
        x = v;
        y = k * r;
        prev = k;
      }
    blocks.push_back({prev, up(PROB * (i128)x, y)});
    levels.push_back(blocks);
  }
  vector<vector<int>> choices;
  int counts[4][64] = {};
  for (int h = 0; h < 4; h++) {
    set<int> masks;
    for (int a = 0; a < factors[h]; a++) {
      int mask = 0;
      for (int i = 0; i < 6; i++)
        if (rows[i] % factors[h] == a)
          mask |= 1 << i;
      if (mask)
        masks.insert(mask);
    }
    choices.emplace_back(masks.begin(), masks.end());
    for (int v = 0; v < 64; v++)
      for (int m : masks)
        counts[h][v] = max(counts[h][v], popcount(unsigned(v & m)));
  }
  for (auto t : pool)
    if (t.w * t.d * factors[t.h] <= cutoff)
      heavy.push_back(t.h);
  vector<State> states;
  function<void(int, ll, ll)> enumeration = [&](int idx, ll mass, ll active) {
    if (idx < (int)levels.size()) {
      for (auto [k, p] : levels[idx])
        enumeration(idx + 1, up((i128)mass * p, PROB), active * k);
      return;
    }
    State st{mass, {}, {}};
    Weights flexible{};
    ll tot = 0;
    for (auto t : pool) {
      ll w = (active % t.d == 0) ? mx / t.w * b : 0;
      tot += w;
      if (t.w * t.d * factors[t.h] <= cutoff)
        st.fixed.push_back(w);
      else
        flexible[t.h] += w;
    }
    if (tot <= target)
      return;
    for (int v = 0; v < 64; v++) {
      st.base[v] = -target * popcount(unsigned(v));
      for (int h = 0; h < 4; h++)
        st.base[v] += counts[h][v] * flexible[h];
    }
    states.push_back(move(st));
  };
  enumeration(0, PROB, 1);
  vector<int> assignment;
  i128 worst = 0;
  function<void()> search = [&] {
    if (assignment.size() != heavy.size()) {
      for (int m : choices[heavy[assignment.size()]]) {
        assignment.push_back(m);
        search();
        assignment.pop_back();
      }
      return;
    }
    i128 total = 0;
    for (auto &st : states) {
      ll best = 0;
      for (int v = 1; v < 64; v++) {
        ll cost = st.base[v];
        for (int i = 0; i < (int)assignment.size(); i++)
          cost += popcount(unsigned(v & assignment[i])) * st.fixed[i];
        best = max(best, cost);
      }
      total += (i128)st.mass * best;
    }
    worst = max(total, worst);
  };
  search();
  return up(worst, PROB / SCALE);
}
int main(int argc, char **argv) {
  if (argc != 2 || (string(argv[1]) != "finite" && string(argv[1]) != "smooth"))
    throw runtime_error("expected finite or smooth");
  bool smooth = string(argv[1]) == "smooth";
  int N = smooth ? 10000000 : 300000;
  int Q = smooth ? 19 : N;
  check_prefix();
  if (smooth)
    retention = {{2, {147, 200}},   {3, {1, 1}},     {5, {171, 200}},
                 {7, {1377, 2000}}, {11, {62, 121}}, {13, {85, 169}},
                 {17, {9, 20}},     {19, {7, 20}}};
  else
    retention = {{2, {47, 64}},       {3, {1, 1}},         {5, {4, 5}},
                 {7, {6889, 10000}},  {11, {5374, 10000}}, {13, {5080, 10000}},
                 {17, {5156, 10000}}, {19, {4661, 10000}}, {23, {3828, 10000}},
                 {29, {3398, 10000}}, {31, {3476, 10000}}, {37, {2693, 10000}},
                 {41, {2427, 10000}}, {43, {2291, 10000}}};
  least.resize(N + 2);
  vector<int> largest(N + 2);
  for (int i = 2; i <= N + 1; i++)
    if (!least[i])
      for (int j = i; j <= N + 1; j += i) {
        if (!least[j])
          least[j] = i;
        largest[j] = i;
      }
  map<int, Terms> layers;
  for (int m = 4; m <= N; m += 2) {
    if (least[m + 1] != m + 1 || (!smooth && m + 1 > N))
      continue;
    int prefix = gcd(m, 12), d = m / prefix;
    if (d == 1)
      continue;
    int q = largest[d];
    if (q > Q)
      continue;
    int power = 1;
    while (d % q == 0) {
      power *= q;
      d /= q;
    }
    layers[q].push_back({d, group(prefix), power});
  }
  array<ll, 3> sums = {SCALE * 6, SCALE * 6, SCALE * 5};
  cout << "q rows visits cache A A_total B B_total C C_total" << endl;
  ll count = 3;
  for (auto [q, list] : layers) {
    count += list.size();
    cache.clear();
    visits = 0;
    ll mx = 1;
    auto [r, b] = rate(q);
    if (r <= 0 || r > b || r * (ll)q < b)
      throw runtime_error("retention");
    for (auto t : list)
      mx = max(mx, t.w);
    target = (b - r) * mx;
    Terms ts;
    Weights ws{};
    for (auto t : list) {
      t.w = mx / t.w * b;
      if (t.d == 1)
        ws[t.h] += t.w;
      else
        ts.push_back(t);
    }
    Answer result{};
    if (q < 29)
      result = eval(ts, ws);
    else {
      memo.clear();
      Scalar c;
      for (auto t : list)
        c.push_back({t.d * factors[t.h], mx / t.w * b});
      auto val = scalar(c, target) * 12;
      result = {val, val, val};
    }
    if (!smooth && (q == 5 || q == 7 || q == 11)) {
      auto fixed = heavy(q, list, mx, b, q == 5 ? 150 : q == 7 ? 126 : 198);
      cout << "FIXED " << q << " " << (ll)up(result[0], r * mx) << " "
           << (ll)up(fixed, r * mx) << endl;
      result[0] = min(result[0], fixed);
    }
    if (!result[0] && !result[1] && !result[2])
      continue;
    cout << q << " " << list.size() << " " << visits << " " << cache.size();
    for (int i = 0; i < 3; i++) {
      i128 value = up(result[i], r * mx);
      if (value > 12 * SCALE)
        throw runtime_error("stage");
      ll loss = (ll)value;
      sums[i] += loss;
      cout << " " << loss << " " << sums[i];
    }
    cout << endl;
  }
  ll worst = *max_element(sums.begin(), sums.end());
  if (worst >= 12 * SCALE)
    throw runtime_error("inconclusive");
  cout << "COUNT " << count << " LOSS " << worst << " DEN " << 12 * SCALE
       << endl;
}
