#ifndef SPECTRAL_HODGE_H
#define SPECTRAL_HODGE_H

#include "core.h"

/* Closed triangulations up to the icosahedron. The graph and link rows
   are bit masks. The i-th edge is the i-th increasing pair present. */
enum { HD_DIM = 30, HD_NV = 12, HD_NF = 20 };
typedef int hd_matrix[HD_DIM][HD_DIM];

static void hd_connected(unsigned vertices, const unsigned *adj) {
    require(vertices != 0, "empty link");
    unsigned seen = vertices & (0u - vertices), old;
    do {
        old = seen;
        for (int i = 0; i < HD_NV; ++i)
            if ((seen >> i) & 1u) seen |= adj[i];
    } while (seen != old);
    require(seen == vertices, "disconnected surface or link");
}

static int hd_boundaries(int n, int nf, int faces[][3], hd_matrix *d, int *deg) {
    unsigned graph[HD_NV] = {0}, link[HD_NV][HD_NV] = {{0}};
    int uses[HD_NV][HD_NV] = {{0}}, edge[HD_NV][HD_NV] = {{0}};
    int previous = -1;
    for (int t = 0; t < nf; ++t) {
        int a = faces[t][0], b = faces[t][1], c = faces[t][2];
        require(0 <= a && a < b && b < c && c < n, "triangle vertices");
        int code = (a*n + b)*n + c;
        require(code > previous, "triangle order");
        previous = code;
        for (int i = 0; i < 3; ++i) {
            int v = faces[t][i], x = faces[t][(i+1)%3], y = faces[t][(i+2)%3];
            graph[v] |= (1u << x) | (1u << y);
            link[v][x] |= 1u << y;
            link[v][y] |= 1u << x;
            ++uses[x][y];
            ++uses[y][x];
        }
    }
    hd_connected((1u << n) - 1, graph);
    int m = 0;
    for (int a = 0; a < n; ++a) {
        hd_connected(graph[a], link[a]);
        for (int b = a + 1; b < n; ++b) if (uses[a][b]) {
            require(uses[a][b] == 2 && m < HD_DIM, "edge coface count");
            edge[a][b] = m;
            d[1][a][m] = -1;
            d[1][b][m] = 1;
            ++deg[a];
            ++deg[b];
            ++m;
        }
    }
    for (int t = 0; t < nf; ++t) {
        int a = faces[t][0], b = faces[t][1], c = faces[t][2];
        d[2][edge[a][b]][t] = 1;
        d[2][edge[a][c]][t] = -1;
        d[2][edge[b][c]][t] = 1;
        for (int v = 0; v < n; ++v) {
            int value = 0;
            for (int j = 0; j < m; ++j) value += d[1][v][j] * d[2][j][t];
            require(value == 0, "boundary squared");
        }
    }
    return m;
}

/* Fraction-free elimination on signed incidence matrices. Bareiss entries
   are minors of order <= 20 with column norms <= sqrt(3). */
static int hd_rank_q(int rows, int cols, hd_matrix d) {
    I a[HD_DIM][HD_DIM], prev = 1;
    for (int i = 0; i < rows; ++i)
        for (int j = 0; j < cols; ++j) a[i][j] = d[i][j];
    int r = 0;
    for (int j = 0; j < cols && r < rows; ++j) {
        int p = r;
        while (p < rows && !a[p][j]) ++p;
        if (p == rows) continue;
        for (int k = j; k < cols; ++k) {
            I tmp = a[p][k];
            a[p][k] = a[r][k];
            a[r][k] = tmp;
        }
        for (int i = r+1; i < rows; ++i)
            for (int k = j+1; k < cols; ++k) {
                I num = a[i][k]*a[r][j] - a[i][j]*a[r][k];
                require(num % prev == 0, "nonintegral Bareiss update");
                a[i][k] = num / prev;
            }
        prev = a[r][j];
        ++r;
    }
    return r;
}

static int hd_rank_f2(int rows, int cols, hd_matrix d) {
    uint32_t basis[HD_DIM] = {0};
    int rank = 0;
    for (int i = 0; i < rows; ++i) {
        uint32_t row = 0;
        for (int j = 0; j < cols; ++j)
            if (d[i][j]) row |= UINT32_C(1) << j;
        for (int j = 0; j < cols; ++j) if ((row >> j) & 1u) {
            if (basis[j]) row ^= basis[j];
            else {
                basis[j] = row;
                ++rank;
                break;
            }
        }
    }
    return rank;
}

static void hd_degree(int n, int lower, int upper, hd_matrix down, hd_matrix up,
                      int rank_down, int rank_up) {
    hd_matrix lap = {{0}};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            for (int k = 0; k < lower; ++k) lap[i][j] += down[k][i]*down[k][j];
            for (int k = 0; k < upper; ++k) lap[i][j] += up[i][k]*up[j][k];
            require(read_i() == lap[i][j], "Hodge Laplacian");
        }
    /* Bound every numerator BEFORE multiplication. A dot product fits in
       30*10^18, and a cleared sum of three projectors fits in 3*10^27. */
    I p[3][HD_DIM][HD_DIM], den[3];
    int ranks[] = {rank_down, rank_up, n - rank_down - rank_up};
    for (int t = 0; t < 3; ++t) {
        den[t] = read_i();
        require(0 < den[t] && den[t] <= 1000000000, "projector denominator");
        I g = den[t], trace = 0;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                I x = read_i();
                require(-den[t] <= x && x <= den[t], "projector entry");
                p[t][i][j] = x;
                g = gcd_i(g, x);
                if (j < i) require(p[t][j][i] == x, "projector symmetry");
            }
            trace += p[t][i][i];
        }
        require(g == 1 && trace == ranks[t]*den[t], "projector scale or trace");
    }
    for (int i = 0; i < n; ++i) {
        /* Each column of the corresponding incidence map must be fixed.
           The trace fixes the dimension, so containment implies equality. */
        for (int j = 0; j < lower; ++j) {
            I s = 0;
            for (int k = 0; k < n; ++k) s += p[0][i][k]*down[j][k];
            require(s == den[0]*down[j][i], "exact image");
        }
        for (int j = 0; j < upper; ++j) {
            I s = 0;
            for (int k = 0; k < n; ++k) s += p[1][i][k]*up[k][j];
            require(s == den[1]*up[i][j], "coexact image");
        }
        for (int j = 0; j < n; ++j) {
            I sum = 0, h = 0;
            for (int t = 0; t < 3; ++t) {
                sum += p[t][i][j] * den[(t+1)%3] * den[(t+2)%3];
                for (int u = 0; u <= t; ++u) {
                    I s = 0;
                    for (int k = 0; k < n; ++k) s += p[t][i][k]*p[u][k][j];
                    require(s == (u == t ? den[t]*p[t][i][j] : 0),
                            "projector products");
                }
            }
            require(sum == (i == j ? den[0]*den[1]*den[2] : 0), "resolution");
            for (int k = 0; k < n; ++k) h += lap[i][k]*p[2][k][j];
            require(h == 0, "harmonic kernel");
        }
    }
}

static int hd_unit(int low) {
    int x = read_int();
    require(low <= x && x <= 1, "torsion encoding");
    return x;
}

static void hd_torsion(int n, int m, int nf, hd_matrix d1, hd_matrix d2) {
    int z[HD_DIM], b[HD_DIM], a[HD_DIM], pairing = 0;
    for (int i = 0; i < m; ++i) z[i] = hd_unit(-1);
    for (int i = 0; i < nf; ++i) b[i] = hd_unit(-1);
    for (int i = 0; i < m; ++i) {
        a[i] = hd_unit(0);
        pairing += a[i]*z[i];
        int s = 0;
        for (int j = 0; j < nf; ++j) s += d2[i][j]*b[j];
        require(s == 2*z[i], "double boundary");
    }
    for (int i = 0; i < n; ++i) {
        int s = 0;
        for (int j = 0; j < m; ++j) s += d1[i][j]*z[j];
        require(s == 0, "integral cycle");
    }
    for (int i = 0; i < nf; ++i) {
        int s = 0;
        for (int j = 0; j < m; ++j) s += d2[j][i]*a[j];
        require(s % 2 == 0, "binary cocycle");
    }
    require(pairing % 2 != 0, "binary pairing");
}

static void verify_hodge(int n, int nf, int faces[][3], int betti[6]) {
    require(0 < n && n <= HD_NV && 0 < nf && nf <= HD_NF, "surface capacity");
    hd_matrix d[4] = {{{0}}};
    int deg[HD_NV] = {0};
    int m = hd_boundaries(n, nf, faces, d, deg), chi = n - m + nf;
    int dims[] = {n, m, nf};
    for (int k = 0; k < 3; ++k) require(read_i() == dims[k], "face counts");
    require(read_i() == chi, "Euler characteristic");

    int ranks[2][4] = {{0}};
    for (int field = 0; field < 2; ++field) {
        int *r = ranks[field], euler = 0;
        for (int k = 1; k <= 2; ++k)
            r[k] = field ? hd_rank_f2(dims[k-1], dims[k], d[k])
                         : hd_rank_q(dims[k-1], dims[k], d[k]);
        for (int k = 0; k < 3; ++k) {
            int beta = dims[k] - r[k] - r[k+1];
            require(beta >= 0 && read_i() == beta, "Betti data");
            betti[3*field+k] = beta;
            euler += (k == 1 ? -beta : beta);
        }
        require(euler == chi, "Euler-Poincare");
    }
    int sixths = 0;
    for (int i = 0; i < n; ++i) {
        require(eq(read_q(), q(6 - deg[i], 6)), "angle defect");
        sixths += 6 - deg[i];
    }
    require(sixths == 6*chi, "Gauss-Bonnet");
    for (int k = 0; k < 3; ++k)
        hd_degree(dims[k], k ? dims[k-1] : 0, k < 2 ? dims[k+1] : 0,
                  d[k], d[k+1], ranks[0][k], ranks[0][k+1]);
    if (ranks[0][2] != ranks[1][2]) hd_torsion(n, m, nf, d[1], d[2]);
}
#endif
