// Lower bounds on the specified Bellman comparison, never on covered density.
// All fixed-point values and transfer weights are lower bounds in units 1/S.
// Compile with signed integer overflow checks as specified in README.md.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Z = int64_t;
using Big = __int128_t;
constexpr Z S = 1000000000000LL;
constexpr int R = 65536;
constexpr int cut = 10000000;
constexpr int shared = 13;

Z nonnegative(Big n) {
    if (n < 0 || n > INT64_MAX) throw range_error("fixed-point range");
    return Z(n);
}
struct Interval { int lo, hi; };
using Box = vector<Interval>;
using Values = vector<Z>;
struct Layer {
    int p, need, stop;
    // Children with positive exponent start at end.size() and run consecutively
    // by parent. The zero child reuses its parent's index.
    vector<int> end, order;
    Values alpha, base, slope;
    Layer(int prime, int required = 1, int cap = 0)
        : p(prime), need(required), stop(cap) {}
};
struct Search {
    vector<Layer> tree;
    Values terminal;
    Box domain;
    Z goal, minimum = INT64_MAX;
    int visits = 0;

    // Per-node minimum over an interval, using the exact plateau test.
    void backward(int k, Interval c, const Values &input) {
        auto &t = tree[k];
        int p = t.p, pos = int(t.end.size());
        t.base.resize(pos);
        t.slope.resize(pos);
        for (int n = 0; n < int(t.end.size()); ++n) {
            Z v = input[n], om = 0, a = t.alpha[n];
            for (Z b = p; pos < t.end[n]; b *= p, ++pos) {
                Z diff = max<Z>(0, input[pos]-v);
                om += b == t.stop ? diff/b : nonnegative(Big(diff)*(p-1)/(b*p));
            }
            Z x = t.slope[n] = om+a-S;
            if (x >= 0) {
                t.base[n] = nonnegative(Big(v)+S+Big(c.lo)*x/R);
            } else if (Big(c.hi)*(S-a) >= S*R) {
                t.base[n] = nonnegative(Big(v)+Big(om)*S/(S-a));
            } else {
                t.base[n] = nonnegative(Big(v)+S-(Big(c.hi)*(-x)+R-1)/R);
            }
        }
        if (pos != int(input.size())) throw logic_error("dimension");
    }

    Z raw(const Box &box) {
        const Values *v = &terminal;
        for (int k = int(box.size())-1; k >= 0; --k) {
            backward(k, box[k], *v);
            v = &tree[k].base;
        }
        return (*v)[0];
    }

    // A rate must be shared across nodes of a layer. Propagate the minimum
    // influence of each node to the root, then pair opposing slopes.
    Z improved(const Box &box) {
        Z total = raw(box);
        Values w(tree[box.size()-1].end.back());
        w[0] = S;
        for (int k = 0; k < int(box.size()); ++k) {
            const auto &t = tree[k];
            int p = t.p, pos = int(t.end.size());
            const auto [l,h] = box[k];
            Big budget = 0, paid = 0;
            for (int n = 0; n < int(t.end.size()); ++n)
                if (t.slope[n] > 0) budget += Big(t.slope[n])*w[n];
            for (int n : t.order) {
                if (!budget || h == l) break;
                if (t.slope[n] >= 0 || !w[n]) continue;
                Z z = min<Z>(h, S*R/(S-t.alpha[n]));
                if (z <= l) break;
                Big part = min(budget, Big(-t.slope[n])*w[n]);
                paid += part*(z-l);
                budget -= part;
            }
            total = nonnegative(Big(total)+paid/(S*R));
            if (total > goal || k+1 == int(box.size())) break;
            const auto &next = tree[k+1].base;
            for (int n = 0; n < int(t.end.size()); ++n) {
                Z c = t.alpha[n] >= S ? l : min<Z>(l, S*R/(S-t.alpha[n]));
                Z v = nonnegative(Big(c)*w[n]/R);
                for (Z b = p; pos < t.end[n]; b *= p, ++pos) {
                    w[pos] = b == t.stop ? v/b : v*(p-1)/(b*p);
                    if (next[pos] < next[n]) w[pos] = 0;
                }
                w[n] = nonnegative(Big(w[n])*(p*R-h)/(p*R));
            }
        }
        return total;
    }

    void prove(const Box &box, Z lower, int depth) {
        ++visits;
        Z test = lower > goal ? lower : improved(box);
        if (test > goal) {
            minimum = min(minimum, test);
            return;
        }
        if (visits > 2000000 || depth > 130) throw runtime_error("search limit");
        Z best = -1;
        int arg = -1;
        for (int i = 0; i < int(box.size()); ++i) {
            auto [l,h] = box[i];
            if (l+1 >= h) continue;
            auto left = box, right = box;
            left[i].hi = right[i].lo = (l+h)/2;
            Z a = min(goal+1, raw(left))-lower;
            Z b = min(goal+1, raw(right))-lower;
            Z score = 3*min(a,b)+max(a,b);
            if (score > best) { best = score; arg = i; }
        }
        if (arg < 0) throw runtime_error("unresolved box");
        auto left = box, right = box;
        left[arg].hi = right[arg].lo = (box[arg].lo+box[arg].hi)/2;
        prove(left, raw(left), depth+1);
        prove(right, raw(right), depth+1);
    }

    void run(int H, int P, Z target) {
        goal = target;
        vector<bool> prime(H+2,true);
        for (int i = 2; i <= (H+1)/i; ++i) if (prime[i])
            for (int j = i*i; j <= H+1; j += i) prime[j] = false;
        tree = {{2,1,4},{3,1,3},{2,4},{3,3}};
        for (int p = 5; p <= P; ++p) if (prime[p]) tree.emplace_back(p);
        vector<int> state{1};
        for (auto &t : tree) {
            const int size = int(state.size());
            for (int j = 0; j < size; ++j) {
                Z x = state[j];
                if ((t.p <= 3 || x%2 == 0) && x%t.need == 0) {
                    for (Z b = t.p; x*b <= cut; b *= t.p) {
                        state.push_back(int(x*b));
                        if (b == t.stop) break;
                    }
                }
                t.end.push_back(int(state.size()));
            }
            if (t.p <= shared) domain.push_back({R,t.p*R});
        }
        unordered_map<int,int> index;
        for (int i = 0; i < int(state.size()); ++i)
            if (!index.emplace(state[i],i).second) throw logic_error("duplicate state");
        terminal.assign(state.size(),0);
        int rows = 0;
        for (int k = int(tree.size())-1; k >= 0; --k) {
            auto &t = tree[k];
            int p = t.p, size = int(t.end.size());
            t.alpha.assign(size,0);
            for (int n = 0; n < size; ++n) {
                Z x = state[n];
                if (x%t.need || (p >= 3 && x%2)) continue;
                for (Z b = p; x*b <= H; b *= p) {
                    if (x*b >= 4 && prime[x*b+1]) {
                        t.alpha[n] += S/b;
                        ++rows;
                    }
                    if (b == t.stop) break;
                }
            }
            // Divisor zeta transform, one pass per earlier prime.
            for (int j = 0; j < k; ++j) {
                if (j == 2 || j == 3) continue;
                int r = tree[j].p;
                for (int y = 0; y < size; ++y) if (state[y]%r == 0) {
                    auto z = index.find(state[y]/r);
                    if (z == index.end()) {
                        if (state[y]/r % 2 == 0) throw logic_error("missing even state");
                    } else {
                        if (z->second >= y) throw logic_error("zeta order");
                        t.alpha[y] += t.alpha[z->second];
                    }
                }
            }
            if (p <= shared) {
                t.order.resize(size);
                iota(t.order.begin(),t.order.end(),0);
                sort(t.order.begin(),t.order.end(),[&](int x,int y){
                    return t.alpha[x] > t.alpha[y];
                });
            } else {
                backward(k, {R,p*R}, terminal);
                terminal.swap(t.base);
                Values().swap(t.base);
                Values().swap(t.alpha);
                Values().swap(t.slope);
                vector<int>().swap(t.end);
            }
        }
        cout << "H " << H << " P " << P << " rows " << rows
             << " virtual states " << state.size() << endl;
        domain[0] = {R,R};
        for (int c : {R,3*R/2,3*R}) {
            domain[1] = {c,c};
            int before = visits;
            prove(domain,raw(domain),0);
            cout << "ternary rate numerator " << c << " of " << R
                 << " boxes visited " << visits-before << endl;
        }
        if (minimum <= goal || minimum == INT64_MAX) throw logic_error("minimum");
        cout << "PASS lower " << minimum << " / " << S << " visits " << visits << endl;
    }
};
int main() {
    Search().run(1000000,43,S);
    Search().run(10000000,73,S+S/100);
}
