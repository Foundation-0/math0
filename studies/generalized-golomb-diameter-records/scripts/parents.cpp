// Enumerate the relevant cyclic parents of Gupta (2026), Sec. 7.
// All fields use base-p coefficient vectors in order of increasing degree.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Vec = vector<int>;

struct Field {
    int p, size;
    Vec power;
    int plus(int a, int b) const {
        int s = 0;
        for (int w = 1; a || b; w *= p, a /= p, b /= p)
            s += (a % p + b % p) % p * w;
        return s;
    }
    Field(int p0, int size0) : p(p0), size(size0), power(size - 1) {
        // Try relations X^degree = c. Full period on nonzero vectors
        // establishes both that the quotient is a field and X is primitive.
        int high = size / p;
        Vec multiple(p), seen(size);
        for (int c = 1; c < size; ++c) {
            if (c % p == 0) continue;
            for (int j = 1; j < p; ++j) multiple[j] = plus(multiple[j-1], c);
            int x = 1, k = 0;
            while (x && seen[x] != c) {
                seen[x] = c;
                power[k++] = x;
                x = plus((x % high) * p, multiple[x / high]);
            }
            if (k == size - 1 && x == 1) return;
        }
        throw runtime_error("primitive polynomial missing");
    }
    // Relative trace from the quadratic or cubic extension.
    Vec trace_set(int q, bool cubic) const {
        int order = size - 1;
        int period = cubic ? q*q+q+1 : order;
        Vec a;
        for (int i = 0; i < period; ++i) {
            int t = plus(power[i], power[i*q % order]);
            if (cubic) t = plus(t, power[i*q*q % order]);
            if (t == (cubic ? 0 : 1)) a.push_back(i);
        }
        if (int(a.size()) != q + int(cubic)) throw runtime_error("trace size");
        return a;
    }
};

struct Result {
    int d = 1000000, q = 0, factor = 0, unit = 0;
    char family = '?';
    Vec marks;
};
Result best[4][125];
void inspect(char family, int q, int period, const Vec &original) {
    for (int h = 1; h <= 3; ++h) {
        if (period % h) continue;
        int m = period / h;
        Vec b;
        for (int x : original) b.push_back(x % m);
        sort(b.begin(), b.end());
        b.erase(unique(b.begin(), b.end()), b.end());
        int k = b.size();
        if (k < 19) continue;
        Vec count(m);
        for (int x : b) for (int y : b) if (x != y) ++count[(x-y+m) % m];
        int gmin = *max_element(count.begin(), count.end());
        if (gmin > h) throw runtime_error("parent multiplicity");
        Vec a(2*k);
        for (int u = 1; u <= m/2; ++u) if (gcd(u,m) == 1) {
            for (int i = 0; i < k; ++i) a[i] = u*b[i] % m;
            sort(a.begin(), a.begin()+k);
            for (int i = 0; i < k; ++i) a[i+k] = a[i]+m;
            for (int n = 19; n <= min(k,124); ++n) {
                if (n > 32 && n != 50 && n != 124) continue;
                for (int i = 0; i < k; ++i) {
                    int d = a[i+n-1]-a[i];
                    for (int g = max(2,gmin); g <= 3; ++g) {
                        auto &r = best[g][n];
                        if (d >= r.d) continue;
                        r = {d,q,h,u,family,{}};
                        for (int j = 0; j < n; ++j) r.marks.push_back(a[i+j]-a[i]);
                    }
                }
            }
        }
    }
}
int main() {
    // Smaller q, higher permitted RDS degrees and eligible Paley sets
    // cannot supply 19 marks for g <= 3.
    for (int q = 18; q <= 127; ++q) {
        int p = 2, rem = q;
        while (q % p) ++p;
        while (rem % p == 0) rem /= p;
        if (rem != 1) continue;
        inspect('B', q, q*q-1, Field(p,q*q).trace_set(q,false));
        inspect('S', q, q*q+q+1, Field(p,q*q*q).trace_set(q,true));
        if (p == q) {
            Field f(p,p);
            Vec r;
            for (int i = 0; i < p-1; ++i)
                r.push_back(i + (p-1)*((i+p-f.power[i]) % p));
            inspect('R', q, p*(p-1), r);
        }
    }
    for (int g : {2,3}) for (int n = 19; n <= 124; ++n) {
        auto &r = best[g][n];
        if (!r.q) continue;
        if (n < 50 && (g == 2 ? (n != 20 && n != 21 && n != 22 && n != 24) : n > 28)) continue;
        cout << g << " " << n << " " << r.d << " " << r.family << " "
             << r.q << " " << r.factor << " " << r.unit;
        for (int x : r.marks) cout << " " << x;
        cout << '\n';
    }
}
