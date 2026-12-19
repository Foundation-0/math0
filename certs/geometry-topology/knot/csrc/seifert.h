/* Knot surfaces and exact matrix pencils. See SEIFERT.md for bounds.
 * Include after <stdint.h> and typedef __int128 I.
 */
#ifndef KNOT_SEIFERT_H
#define KNOT_SEIFERT_H

typedef int SfMatrix[20][20];

static int64_t sf_inv(int64_t a, int64_t p)
{
    int64_t v = 1;
    for (int64_t k = p - 2; k; k >>= 1) {
        if (k & 1) v = v * a % p;
        a = a * a % p;
    }
    return v;
}

static int64_t sf_value(int d, SfMatrix b, SfMatrix c, int t, int64_t p)
{
    int64_t a[20][20], det = 1;
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j)
            a[i][j] = b[i][j] + t * c[i][j];
    for (int k = 0; k < d; ++k) {
        int h = k;
        while (h < d && !a[h][k]) ++h;
        if (h == d) return 0;
        if (h != k) {
            det = -det;
            for (int j = k; j < d; ++j) {
                int64_t tmp = a[k][j];
                a[k][j] = a[h][j];
                a[h][j] = tmp;
            }
        }
        det = det * a[k][k] % p;
        int64_t inv = sf_inv(a[k][k], p);
        for (int i = k + 1; i < d; ++i) {
            if (!a[i][k]) continue;
            int64_t f = a[i][k] * inv % p;
            for (int j = k + 1; j < d; ++j)
                a[i][j] = (a[i][j] - f * a[k][j]) % p;
        }
    }
    return det;
}

/* Values at 0,...,d -> divided differences -> monomials -> centered CRT. */
static void sf_pencil(int d, SfMatrix b, SfMatrix c, I coef[21])
{
    static const int64_t prime[] = {1000000007, 1000000009, 998244353, 1004535809};
    I modulus = 1;
    for (int i = 0; i <= d; ++i) coef[i] = 0;
    for (int k = 0; k < 4; ++k) {
        int64_t p = prime[k], a[21];
        for (int i = 0; i <= d; ++i) a[i] = sf_value(d, b, c, i, p);
        for (int i = 1; i <= d; ++i) {
            int64_t inv = sf_inv(i, p);
            for (int j = d; j >= i; --j)
                a[j] = (a[j] - a[j - 1]) * inv % p;
        }
        for (int i = d - 1; i >= 0; --i)
            for (int j = i; j < d; ++j)
                a[j] = (a[j] - i * a[j + 1]) % p;
        int64_t inv = sf_inv((int64_t)(modulus % p), p);
        for (int i = 0; i <= d; ++i) {
            int64_t delta = (a[i] - (int64_t)(coef[i] % p)) * inv % p;
            if (delta < 0) delta += p;
            coef[i] += modulus * delta;
        }
        modulus *= p;
    }
    for (int i = 0; i <= d; ++i)
        if (coef[i] > modulus / 2) coef[i] -= modulus;
}

/* Recover the ordered spanning forest basis by integrating edge vectors
 * from a common origin in each tree. Closing edges have a cycle defect.
 */
static int sf_form(int n, int pd[][5], int d, SfMatrix matrix)
{
    if (!n) return !d;
    int next[41] = {0}, edge[41] = {0}, owner[41] = {0};
    int first[22] = {0}, u[20] = {0}, v[20] = {0}, disks = 0;
    for (int i = 0; i < n; ++i) {
        int positive = pd[i][0] > 0;
        int l = pd[i][positive ? 2 : 1], r = pd[i][positive ? 1 : 4];
        if (l == r || next[l] || next[r]) return 0;
        next[l] = pd[i][positive ? 3 : 2];
        next[r] = pd[i][positive ? 4 : 3];
        edge[l] = i + 1;
        edge[r] = -i - 1;
    }
    for (int a = 1; a <= 2 * n; ++a) {
        if (owner[a]) continue;
        if (disks == 21) return 0;
        first[++disks] = a;
        int b = a;
        do {
            if (!b || !edge[b] || owner[b]) return 0;
            owner[b] = disks;
            if (edge[b] > 0) u[edge[b] - 1] = disks;
            else v[-edge[b] - 1] = disks;
            b = next[b];
        } while (a != b);
    }
    if (disks < 2 || n + 1 - disks != d) return 0;
    int group[22], path[22][20] = {{0}}, cycle[20][20] = {{0}}, rank = 0;
    for (int k = 1; k <= disks; ++k) group[k] = k;
    for (int e = 0; e < n; ++e) {
        if (!u[e] || !v[e] || u[e] == v[e]) return 0;
        int du = group[u[e]], dv = group[v[e]], z[20];
        for (int f = 0; f < n; ++f)
            z[f] = path[u[e]][f] - path[v[e]][f] + (e == f);
        if (du == dv) {
            if (rank == d) return 0;
            for (int f = 0; f < n; ++f) cycle[rank][f] = z[f];
            ++rank;
        } else {
            for (int k = 1; k <= disks; ++k) {
                if (group[k] != dv) continue;
                group[k] = du;
                for (int f = 0; f < n; ++f) path[k][f] += z[f];
            }
        }
    }
    if (rank != d) return 0;
    int side[20][22] = {{0}}, turn[20][41] = {{0}};
    for (int i = 0; i < d; ++i) {
        for (int a = 1; a <= 2 * n; ++a) {
            int sign = edge[a] > 0 ? 1 : -1;
            int flow = cycle[i][edge[a] * sign - 1];
            if (!flow) continue;
            if (flow < -1 || flow > 1 || side[i][owner[a]] == -sign) return 0;
            side[i][owner[a]] = sign;
            turn[i][a] = sign * flow;
        }
    }
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j <= i; ++j) {
            int x = matrix[i][j], y = matrix[j][i];
            if (x < -disks || x > disks || y < -disks || y > disks) return 0;
            int twice = 0, split = 0;
            for (int k = 1; k <= disks; ++k) {
                if (!side[i][k] || !side[j][k]) continue;
                if (side[i][k] != side[j][k]) {
                    if (split) return 0;
                    split = side[i][k];
                }
                int start = first[k];
                for (int a = start; next[a] != start; a = next[a])
                    for (int b = next[a]; b != start; b = next[b])
                        twice += turn[i][a] * turn[j][b] - turn[i][b] * turn[j][a];
            }
            if (2 * (y - x) != twice) return 0;
            if (split) {
                if (split > 0 ? y : x) return 0;
            } else {
                int overlap = 0;
                for (int e = 0; e < n; ++e)
                    overlap += pd[e][0] * cycle[i][e] * cycle[j][e];
                if (x + y != -overlap) return 0;
            }
        }
    }
    return 1;
}

/* Eliminate the overpass continuations. Delete the last relation and arc
 * from the Wirtinger matrix, then compare up to a unit +/- t^k.
 */
static int sf_wirtinger(int n, int pd[][5], int alex[])
{
    if (!n) return alex[20] == 1;
    int next[41] = {0}, arc[41] = {0};
    for (int i = 0; i < n; ++i) {
        int s = pd[i][0];
        next[pd[i][3-s]] = pd[i][3+s];
    }
    for (int i = 0; i < n; ++i) {
        for (int a = pd[i][3]; a; a = next[a]) {
            if (arc[a]) return 0;
            arc[a] = i + 1;
        }
    }
    for (int a = 1; a <= 2 * n; ++a) if (!arc[a]) return 0;
    SfMatrix b = {{0}}, c = {{0}};
    for (int i = 0; i < n; ++i) {
        int s = pd[i][0], over = arc[pd[i][3-s]] - 1;
        ++c[i][arc[pd[i][2-s]] - 1];
        --b[i][arc[pd[i][2+s]] - 1];
        ++b[i][over];
        --c[i][over];
    }
    I fox[21], unit = 0;
    sf_pencil(n - 1, b, c, fox);
    for (int i = 0; i < n; ++i) unit += fox[i];
    if (unit != 1 && unit != -1) return 0;
    int i = 0, j = 0;
    while (i < n && !fox[i]) ++i;
    while (j < 41 && !alex[j]) ++j;
    while (i < n || j < 41) {
        if ((i < n ? fox[i] : 0) != (j < 41 ? unit * alex[j] : 0)) return 0;
        ++i;
        ++j;
    }
    return 1;
}

static int surface(int n, int pd[][5], int d, int matrix[][20],
                   int alex[], int conway[], int signature)
{
    if (n < 0 || n > 20 || d < 0 || d > 18 || (d & 1)) return 0;
    for (int i = 0; i < n; ++i) {
        if (pd[i][0] != 1 && pd[i][0] != -1) return 0;
        for (int j = 1; j <= 4; ++j)
            if (pd[i][j] < 1 || pd[i][j] > 2*n) return 0;
    }
    if (!sf_form(n, pd, d, matrix)) return 0;
    SfMatrix b = {{0}}, c = {{0}};
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j) {
            b[i][j] = -matrix[j][i];
            c[i][j] = matrix[i][j];
        }
    I coef[21], check[41] = {0}, total = 0;
    sf_pencil(d, b, c, coef);
    for (int i = 0; i <= d; ++i) total += coef[i];
    if (total != 1) return 0;
    for (int i = 0; i < 41; ++i) {
        int k = i - 20, j = k + d / 2;
        if (alex[i] != (j < 0 || j > d ? 0 : coef[j])) return 0;
        if (alex[i] != alex[40-i]) return 0;
        if (!conway[i]) continue;
        if (k < 0 || k > d || (k & 1)) return 0;
        I a = conway[i];
        for (int h = 0; h <= k; ++h) {
            check[20 + k/2 - h] += a;
            a = -a * (k - h) / (h + 1);
        }
    }
    for (int i = 0; i < 41; ++i) if (check[i] != alex[i]) return 0;
    if (!sf_wirtinger(n, pd, alex)) return 0;
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j) {
            b[i][j] -= matrix[i][j];
            c[i][j] = i == j;
        }
    /* The symmetric sum has real eigenvalues. Descartes is exact here. */
    sf_pencil(d, b, c, coef);
    if (!coef[0]) return 0;
    int last = 1, positive = 0;
    for (int i = d; i >= 0; --i) {
        if (!coef[i]) continue;
        int sign = coef[i] > 0 ? 1 : -1;
        positive += sign != last;
        last = sign;
    }
    return signature == 2 * positive - d;
}
#endif
