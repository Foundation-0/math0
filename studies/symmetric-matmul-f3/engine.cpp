#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
// A vector is stored as a base-three integer. Two digit blocks
// implement digitwise field addition without cross-coordinate carries.
using L = uint32_t;
int subtab[243][243], lo[19683], hi[19683];
int sum(int a, int b) {
  return subtab[lo[a]][lo[b]] + 243 * subtab[hi[a]][hi[b]];
}
void init() {
  for (int i = 0; i < 19683; i++)
    lo[i] = i % 243, hi[i] = i / 243;
  for (int i = 0; i < 243; i++)
    for (int j = 0; j < 243; j++) {
      int c = 0;
      for (int k = 1; k < 243; k *= 3)
        c += ((i / k % 3 + j / k % 3) % 3) * k;
      subtab[i][j] = c;
    }
}
int opp[19683];
int canonical(int x) { return min(x, opp[x]); }
int add(int x, int y) { return canonical(sum(x, y)); }
using V = vector<int>;

// Required forms and coordinate wires are called terminals. Each has
// a bit. Extra wires (helpers) are enumerated after closing all rules
// whose operands are already available. Each form is stored up to sign.
struct Linear {
  int d, n;
  V forms, helpers;
  L loc[19683] = {}, touch[19683] = {};
  bool block[19683] = {};
  unsigned id[19683] = {}, stamp = 0;
  struct Rule {
    L a, b;
  };
  vector<Rule> rules;
  L start, full;
  int neighbors[24][80], degree[24] = {};
  Linear(int width, const V &t) : d(width) {
    int x = 1;
    for (int i = 0; i < d; i++, x *= 3)
      forms.push_back(x);
    for (int a : t)
      if (find(forms.begin(), forms.end(), a) == forms.end())
        forms.push_back(a);
    n = forms.size();
    start = (1u << d) - 1;
    full = (1u << n) - 1;
    for (int i = 0; i < n; i++) {
      int a = forms[i];
      loc[a] = 1u << i;
      block[a] = true;
    }
    for (int i = 1; i < n; i++)
      for (int j = 0; j < i; j++)
        for (int a : {forms[j], opp[forms[j]]}) {
          L b = loc[add(forms[i], a)];
          neighbors[i][degree[i]++] = add(forms[i], a);
          neighbors[j][degree[j]++] = add(forms[i], a);
          touch[add(forms[i], a)] |= (1u << i) | (1u << j);
          if (b)
            rules.push_back({(1u << i) | (1u << j), b});
        }
  }
  L close(L have) {
    L prev;
    do {
      prev = have;
      for (auto [a, b] : rules)
        if ((a & have) == a)
          have |= b;
    } while (prev != have);
    return have;
  }
  // A terminal without any relation yet must occur in a new relation.
  // With one helper left it must be the sum or difference of that
  // helper and some other terminal or previously selected helper.
  bool search(L have, int rem, L isolated) {

    if (have == full)
      return true;
    if (rem == 0)
      return false;
    int known[48], k = 0;
    for (L a = have; a; a &= a - 1)
      known[k++] = forms[__builtin_ctz(a)];
    for (int a : helpers)
      known[k++] = a;
    int opt[2048], c = 0;
    stamp++;
    if (rem == 1 && isolated) {

      auto consider = [&](int x) {
        if (!x || block[x])
          return;
        L touched = touch[x];

        if ((isolated & ~touched) != 0)
          return;
        for (int i = 1; i < k; i++)
          for (int j = 0; j < i; j++)
            if (add(known[i], known[j]) == x ||
                add(known[i], opp[known[j]]) == x) {
              opt[c++] = x;
              return;
            }
      };
      int i = __builtin_ctz(isolated);
      for (int j = 0; j < degree[i]; j++)
        consider(neighbors[i][j]);
    } else
      for (int i = 1; i < k; i++)
        for (int j = 0; j < i; j++)
          for (int y : {known[j], opp[known[j]]}) {
            int a = add(known[i], y);
            if (!block[a] && id[a] != stamp)
              id[a] = stamp, opt[c++] = a;
          }
    L need = full ^ have;
    for (int j = 0; j < c; j++) {
      // Earlier siblings remain forbidden. If one is used later it
      // can be moved forward to the earlier branch without added cost.
      int x = opt[j];
      block[x] = true;
      L seen = have;
      for (int i = 0; i < k; i++)
        seen |= loc[add(x, known[i])] | loc[add(x, opp[known[i]])];
      if (rem == 1 && seen == have)
        continue;
      size_t prev = rules.size();
      for (L a = need; a; a &= a - 1) {
        int i = __builtin_ctz(a), f = forms[i];
        L b = (loc[add(x, f)] | loc[add(x, opp[f])]) & need;
        if (b)
          rules.push_back({1u << i, b});
      }
      L left = isolated & ~(touch[x] | seen);
      // Maintain the incident terminals of a prospective last helper.
      // Append the two possible signs, restoring these lists on backtracking.
      L saved[24][2];
      if (rem > 1 && left) {
        for (L a = left; a; a &= a - 1) {
          int i = __builtin_ctz(a), f = forms[i];
          for (int z = 0; z < 2; z++) {
            int u = add(x, z ? opp[f] : f);
            neighbors[i][degree[i]++] = u;
            saved[i][z] = touch[u] & (1u << i);
            touch[u] |= 1u << i;
          }
        }
      }
      helpers.push_back(x);
      if (search(close(seen), rem - 1, left))
        return true;
      helpers.pop_back();
      if (rem > 1 && left) {
        for (L a = left; a; a &= a - 1) {
          int i = __builtin_ctz(a);
          for (int z = 1; z >= 0; z--) {
            int u = neighbors[i][--degree[i]];
            touch[u] = (touch[u] & ~(1u << i)) | saved[i][z];
          }
        }
      }
      rules.resize(prev);
    }
    for (int j = 0; j < c; j++)
      block[opt[j]] = false;
    return false;
  }
  bool solve(int k) {
    L isolated = full ^ start;
    for (auto rule : rules)
      isolated &= ~rule.b;
    return search(close(start), k, isolated);
  }
};
// Full product of two independent symmetric matrices over F3.
// The columns of P are p. The columns of P^(-T) are q.
using Triple = array<int, 3>;
using Basis = array<Triple, 3>;
using Row = array<int, 21>;
using Scheme = array<Row, 14>;
constexpr int sym[3][3] = {{0, 1, 2}, {1, 3, 4}, {2, 4, 5}};
constexpr int offsets[] = {0, 6, 12, 21};
void check(bool ok, string msg) {
  if (!ok)
    throw runtime_error(msg);
}
int red(int x) { return ((x % 3 + 4) % 3) - 1; }
Scheme readFile(const string &name) {
  ifstream f(name);
  string header;
  getline(f, header);
  check(header == "ss 3 14", "wrong header");
  Scheme a;
  for (auto &row : a)
    for (auto &x : row)
      check((f >> x) && -1 <= x && x <= 1, "coefficient");
  check(!(f >> header), "trailing input");
  return a;
}
void printList(ostream &o, const V &v, string sep = " ") {
  for (size_t j = 0; j < v.size(); j++)
    o << (j ? sep : "") << v[j];
}
void writeFile(const Scheme &a, const string &path) {
  ofstream out(path);
  out << "ss 3 14\n";
  for (auto &row : a) {
    printList(out, V(row.begin(), row.end()));
    out << "\n";
  }
  check(bool(out), "write factors");
}
bool tensor(const Scheme &a) {
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      for (int y = 0; y < 3; y++)
        for (int z = 0; z < 3; z++) {
          int v = 0;
          for (auto &row : a)
            v += row[i] * row[6 + j] * row[12 + 3 * y + z];
          for (int k = 0; k < 3; k++)
            v -= (sym[y][k] == i && sym[k][z] == j);
          if (red(v))
            return false;
        }
  return true;
}
int support(const Scheme &a) {
  int u = 0;
  for (auto &row : a)
    for (auto v : row)
      u += v != 0;
  return u;
}
int dot(Triple a, Triple b) {
  int z = 0;
  for (int i = 0; i < 3; i++)
    z += a[i] * b[i];
  return red(z);
}
bool dual(const Basis &p, Basis &q) {
  for (int i = 0; i < 3; i++) {
    auto a = p[(i + 1) % 3], b = p[(i + 2) % 3];
    for (int j = 0; j < 3; j++)
      q[i][j] = red(a[(j + 1) % 3] * b[(j + 2) % 3] -
                    a[(j + 2) % 3] * b[(j + 1) % 3]);
    int det = dot(p[i], q[i]);
    if (!det)
      return false;
    for (int &x : q[i])
      x *= det;
  }
  return true;
}
Scheme transform(const Scheme &src, const Basis &p, const Basis &q) {
  Scheme res{};
  for (int t = 0; t < 14; t++)
    for (int s = 0; s < 3; s++) {
      const Basis &left = s == 0 ? p : q, &right = s == 1 ? q : p;
      for (int i = 0; i < 3; i++)
        for (int j = s == 2 ? 0 : i; j < 3; j++) {
          int c = src[t][offsets[s] + (s == 2 ? 3 * i + j : sym[i][j])];
          for (int u = 0; u < 3; u++)
            for (int v = 0; v < 3; v++) {
              int &w = res[t][offsets[s] + (s == 2 ? 3 * u + v : sym[u][v])];
              w = red(w + c * left[u][i] * right[v][j]);
            }
        }
    }
  return res;
}
V targets(const Scheme &a, int s) {
  V out;
  for (auto &row : a) {
    int x = 0;
    for (int i = offsets[s]; i < offsets[s + 1]; i++)
      x = 3 * x + (row[i] + 3) % 3;
    check(x != 0, "zero factor");
    out.push_back(x);
  }
  return out;
}
V unsignedForms(V x) {
  for (auto &v : x)
    v = canonical(v);
  return x;
}
// The transpose of the output stage has 9 inputs and 14 outputs.
// Reversing it adds five gates. Input stages need only a lower bound
// when we are trying to exclude a total of 46.
int lower(const Scheme &a, int cutoff) {
  int cost = 5;
  for (int s = 0; s < 3; s++) {
    Linear p(s == 2 ? 9 : 6, unsignedForms(targets(a, s)));
    cost += p.n - p.d;
    int limit = s < 2 ? 1 : cutoff - cost;
    if (limit >= 0 && !p.solve(limit))
      cost += limit + 1;
    else if (limit > 0) {
      for (int i = 0; i < limit; i++) {
        Linear smaller(s == 2 ? 9 : 6, unsignedForms(targets(a, s)));
        if (smaller.solve(i))
          break;
        cost++;
      }
    }
  }
  return cost;
}
Scheme scan(const Scheme &a) {
  vector<Triple> lines;
  for (int k = 0; k < 27; k++) {
    Triple v{k % 3 - 1, k / 3 % 3 - 1, k / 9 - 1};
    auto it = find_if(v.begin(), v.end(), [](int x) { return x != 0; });
    if (it != v.end() && *it == 1)
      lines.push_back(v);
  }
  int count = 0, weight = 999, hits = 0;
  Scheme best{};
  for (int i = 0; i < 13; i++)
    for (int j = i + 1; j < 13; j++)
      for (int k = j + 1; k < 13; k++) {
        Basis p{lines[i], lines[j], lines[k]}, q{};
        if (!dual(p, q))
          continue;
        count++;
        Scheme b = transform(a, p, q);
        check(tensor(b), "basis change");
        check(lower(b, 46) > 46,
              "found circuit at or below cutoff or inconclusive bound");
        int w = support(b);
        if (w < weight) {
          weight = w;
          hits = 0;
          best = b;
        }
        if (w == weight)
          hits++;
      }
  check(count == 234 && weight == 119 && hits == 1, "orbit statistics");
  cout << "234 bases, minimum support 119 (one representative), no cost below "
          "47\n";
  return best;
}
struct Stage {
  int inputs;
  vector<pair<int, int>> gates;
  V outputs;
  int emit(int a, int b) {
    gates.emplace_back(a, b);
    return inputs + int(gates.size());
  }
};
int signOf(int x) { return x < 0 ? -1 : 1; }
Stage reversed(const Stage &c) {
  Stage t{int(c.outputs.size()), {}, {}};
  vector<V> incoming(c.inputs + c.gates.size() + 1);
  auto send = [&](int i, int j) { incoming[abs(i)].push_back(signOf(i) * j); };
  for (int i = 0; i < t.inputs; i++)
    send(c.outputs[i], i + 1);
  t.outputs.resize(c.inputs);
  for (int i = int(incoming.size()) - 1; i; i--) {
    const V &v = incoming[i];
    check(!v.empty(), "dead wire");
    int x = v[0];
    for (size_t j = 1; j < v.size(); j++)
      x = t.emit(x, v[j]);
    if (i <= c.inputs)
      t.outputs[i - 1] = x;
    else {
      auto [u, w] = c.gates[i - c.inputs - 1];
      send(u, x);
      send(w, x);
    }
  }
  return t;
}
// Realize an optimal set of helpers as explicit signed gates.
Stage synthesize(const V &out, int dim, int budget) {
  Linear p(dim, unsignedForms(out));
  check(p.solve(budget), "helper search");
  Stage c{dim, {}, {}};
  V values;
  for (int i = dim - 1; i >= 0; i--)
    values.push_back(p.forms[i]);
  auto lookup = [&](int x) {
    for (int i = 0; i < int(values.size()); i++) {
      if (values[i] == x)
        return i + 1;
      if (values[i] == opp[x])
        return -i - 1;
    }
    return 0;
  };
  auto issue = [&](int x) {
    if (lookup(x))
      return false;
    for (int i = 0; i < int(values.size()); i++)
      for (int j = 0; j < i; j++)
        for (int k : {1, -1}) {
          int y = sum(values[i], k == 1 ? values[j] : opp[values[j]]);
          if (canonical(y) == x) {
            c.emit(i + 1, k * (j + 1));
            values.push_back(y);
            return true;
          }
        }
    return false;
  };
  for (size_t j = 0;; j++) {
    bool change;
    do {
      change = false;
      for (int x : p.forms)
        change |= issue(x);
    } while (change);
    if (j == p.helpers.size())
      break;
    check(issue(p.helpers[j]), "helper order");
  }
  for (int x : out) {
    int w = lookup(x);
    check(w != 0, "missing output");
    c.outputs.push_back(w);
  }
  return c;
}
using Program = array<Stage, 3>;
void writeProgram(const Program &c, const string &dir) {
  ofstream f(dir + "/circuit.txt"), l(dir + "/stages");
  for (int s = 0; s < 3; s++) {
    auto &stage = c[s];
    f << stage.inputs << " " << stage.gates.size() << " "
      << stage.outputs.size() << "\n";
    l << "def " << "uvw"[s] << " : Stage := ⟨[";
    int i = 0;
    for (auto [x, y] : stage.gates) {
      f << x << " " << y << "\n";
      if (i)
        l << (i % 5 ? ", " : ",\n  ");
      l << "(" << x << ", " << y << ")";
      i++;
    }
    l << "],\n  [";
    printList(l, stage.outputs, ", ");
    l << "]⟩\n";
    printList(f, stage.outputs);
    f << "\n";
  }
  check(f && l, "output error");
}
V run(const Stage &c, V v) {
  check(int(v.size()) == c.inputs, "wrong width");
  auto get = [&](int i) {
    check(i && abs(i) <= int(v.size()), "wire");
    return signOf(i) * v[abs(i) - 1];
  };
  for (auto [a, b] : c.gates)
    v.push_back(red(get(a) + get(b)));
  V out;
  for (int i : c.outputs)
    out.push_back(get(i));
  return out;
}
void compare(const Scheme &a, const Program &c) {
  for (int s = 0; s < 3; s++)
    for (int j = 0; j < c[s].inputs; j++) {
      V x(c[s].inputs);
      x[j] = 1;
      auto y = run(c[s], x);
      for (int k = 0; k < int(y.size()); k++)
        check(y[k] == (s == 2 ? a[j][12 + k] : a[k][6 * s + j]), "linear map");
    }
}
void verify(const Scheme &a, const Program &c) {
  check(tensor(a), "tensor");
  compare(a, c);
  int bad = 0;
  for (int i = 0; i < 14; i++)
    for (int j = 0; j < 21; j++)
      for (int k : {1, -1}) {
        auto b = a;
        b[i][j] = red(b[i][j] + k);
        check(!tensor(b), "undetected substitution");
        bad++;
      }
  vector<V> domain;
  for (int t = 0; t < 729; t++) {
    V v;
    for (int i = 0, n = t; i < 6; i++, n /= 3)
      v.push_back(n % 3 - 1);
    domain.push_back(v);
  }
  auto test = [&](int i, int j) {
    auto &x = domain[i], &y = domain[j];
    V u = run(c[0], x), v = run(c[1], y);
    for (int k = 0; k < 14; k++)
      u[k] = red(u[k] * v[k]);
    V z = run(c[2], u);
    for (int a = 0; a < 3; a++)
      for (int b = 0; b < 3; b++) {
        int h = 0;
        for (int t = 0; t < 3; t++)
          h += x[sym[a][t]] * y[sym[t][b]];
        check(z[3 * a + b] == red(h), "matrix product");
      }
  };
  for (int i = 0; i < 729; i++)
    for (int j = 0; j < 729; j++)
      test(i, j);
  mt19937 rng(27122026);
  uniform_int_distribution<int> sample(0, 728);
  for (int i = 0; i < 10000; i++) {
    int a = sample(rng), b = sample(rng);
    test(a, b);
  }
  cout << "14 products, 47 additions, 324 coefficients, 531441 pairs + 10000 "
          "random, "
       << bad << " mutations rejected\n";
}
int main(int argc, char **argv) {
  check(argc == 2, "expected output directory");
  string dir = argv[1];
  init();
  for (int i = 0; i < 19683; i++)
    opp[i] = sum(i, i);
  Scheme a = readFile("reference.txt"), b = readFile("comparison.txt");
  check(tensor(a) && tensor(b) && support(a) == 140 && support(b) == 120,
        "reference tensors");
  check(lower(a, 50) > 50 && lower(b, 50) > 50, "reference bounds");
  cout << "Fixed reference lower bounds 51 and 51\n";
  Scheme best = scan(a);
  Program c{synthesize(targets(best, 0), 6, 1),
            synthesize(targets(best, 1), 6, 1),
            reversed(synthesize(targets(best, 2), 9, 4))};
  check(c[0].gates.size() == 13 && c[1].gates.size() == 12 &&
            c[2].gates.size() == 22,
        "cost");
  verify(best, c);
  writeFile(best, dir + "/factors.txt");
  writeProgram(c, dir);
}
