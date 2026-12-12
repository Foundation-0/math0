/* Finite rank oracles. Bits, vertices, rows and columns are zero-based.
   The caller supplies require(), i128, record output and register_matroid(). */
#include <string.h>

enum { CM_N = 14, CM_SETS = 1 << CM_N, CM_ROWS = 5, CM_COLS = 10 };
enum cm_id {
    CM_U24, CM_U25, CM_U35, CM_F, CM_NF, CM_FD, CM_NFD, CM_P, CM_NP,
    CM_K3, CM_FIG, CM_K4, CM_K5, CM_K33, CM_K33D, CM_R10, CM_V, CM_SUM, CM_COUNT
};

static const char *const cm_name[] = {
    "U24", "U25", "U35", "F7", "F7m", "F7dual", "F7mdual", "Pappus", "nonPappus",
    "K3", "figure8", "K4", "K5", "K33", "K33dual", "R10", "Vamos", "sum"
};
static const int cm_size[] = {4,5,5,7,7,7,7,9,9,3,4,6,10,9,9,10,8,14};
static const int cm_char[] = {2,3,5,7,0};
static int cm_r[CM_COUNT][CM_SETS];

static int cm_card(int x) {
    int c = 0;
    for (; x; x &= x-1) ++c;
    return c;
}

static int cm_low(int x) { return x & -x; }

/* All elementary squares suffice. Along an inclusion chain their inequalities
   telescope to decreasing marginal gains, hence global submodularity. */
static void check_ranks(int n, const int *r) {
    require(0 <= n && n <= CM_N, "rank table dimension");
    require(r[0] == 0, "empty rank");
    int full = (1<<n)-1;
    for (int s = 0; s <= full; ++s)
        require(0 <= r[s] && r[s] <= cm_card(s), "rank bounds");
    for (int s = 0; s <= full; ++s) {
        for (int a = full ^ s; a; a &= a-1) {
            int x = cm_low(a);
            int d = r[s|x] - r[s];
            require(0 <= d && d <= 1, "unit rank increment");
            for (int b = a^x; b; b &= b-1) {
                int y = cm_low(b);
                require(d >= r[s|x|y]-r[s|y], "rank submodularity");
            }
        }
    }
}

typedef struct { int bases, circuits; } cm_counts;

static cm_counts cm_axioms(int n, const int *r) {
    int last = (1<<n)-1;
    int base[CM_SETS], circuit[CM_SETS], nb = 0, nc = 0;
    unsigned char dependent[CM_SETS] = {0};
    check_ranks(n, r);
    for (int s = 0; s <= last; ++s) {
        if (cm_card(s) == r[s]) {
            if (r[s] == r[last]) base[nb++] = s;
            continue;
        }
        int smaller = 0;
        for (int a = s; a; a &= a-1)
            smaller |= dependent[s ^ cm_low(a)];
        if (!smaller) circuit[nc++] = s;
        dependent[s] = 1;
    }
    require(nb > 0, "empty base family");
    for (int i = 0; i < nb; ++i) {
        for (int j = 0; j < nb; ++j) {
            for (int p = base[i] & ~base[j]; p; p &= p-1) {
                int reduced = base[i] ^ cm_low(p), exchanged = 0;
                for (int q = base[j] & ~base[i]; q; q &= q-1) {
                    if (r[reduced|cm_low(q)] == r[last]) {
                        exchanged = 1;
                        break;
                    }
                }
                require(exchanged, "basis exchange");
            }
        }
    }
    for (int i = 0; i < nc; ++i) {
        for (int j = 0; j < i; ++j) {
            int both = circuit[i] | circuit[j];
            for (int a = circuit[i] & circuit[j]; a; a &= a-1)
                /* A finite set is dependent iff it contains a circuit. */
                require(dependent[both ^ cm_low(a)], "circuit elimination");
        }
    }
    return (cm_counts){nb, nc};
}

static void cm_dual(int n, const int *r, int *dual) {
    int full = (1<<n)-1;
    for (int s = 0; s <= full; ++s)
        dual[s] = cm_card(s) + r[full ^ s] - r[full];
}

/* Expand the survivor mask back into its original ground-set positions. */
static int cm_minor(int n, const int *r, int c, int d, int *out) {
    int full = (1<<n)-1;
    require(!(c & d) && !((c|d) & ~full), "invalid minor masks");
    int kept = full ^ (c|d), k = cm_card(kept);
    for (int s = 0; s < (1<<k); ++s) {
        int a = c, bit = 1;
        for (int p = kept; p; p &= p-1, bit <<= 1)
            if (s & bit) a |= cm_low(p);
        out[s] = r[a] - r[c];
    }
    return k;
}

static void cm_dual_checks(int n, const int *r) {
    int dual[CM_SETS], a[CM_SETS], b[CM_SETS], t[CM_SETS];
    cm_dual(n, r, dual);
    (void)cm_axioms(n, dual);
    cm_dual(n, dual, t);
    require(!memcmp(t, r, (1<<n)*sizeof(int)), "dual involution");
    for (int e = 1; e < (1<<n); e <<= 1) {
        for (int c = 0; c <= e; c += e) {
            cm_minor(n, r, c, e^c, a);
            cm_minor(n, dual, e^c, c, b);
            cm_dual(n-1, a, t);
            require(!memcmp(t, b, (1<<(n-1))*sizeof(int)), "minor duality");
        }
    }
}

typedef struct {
    int m, n, v[CM_ROWS*CM_COLS];
} cm_matrix;

/* Laplace expansion in the top surviving row. For entries bounded by 64
   and order at most five, the absolute expansion sum is <= 5! * 64^5. */
static i128 cm_det(const int *v, int n, int rows, int cols) {
    if (!rows) return 1;
    int i = cm_card(cm_low(rows)-1), sign = 1;
    i128 d = 0;
    for (int p = cols; p; p &= p-1) {
        int bit = cm_low(p), j = cm_card(bit-1);
        if (v[i*n+j])
            d += sign*v[i*n+j]*cm_det(v, n, rows & (rows-1), cols ^ bit);
        sign = -sign;
    }
    return d;
}

static int cm_matches(int n, const int *r, int m, const int *v, int p) {
    require(1 <= n && n <= CM_COLS && 1 <= m && m <= CM_ROWS, "matrix dimension");
    require(p == 0 || p == 2 || p == 3 || p == 5 || p == 7, "field");
    for (int j = 0; j < n*m; ++j)
        require(-64 <= v[j] && v[j] <= 64, "matrix entry bound");
    /* S is independent iff some |S| minor survives in the field. For other
       S, the largest independent subset omits at least one element. */
    int rank[1<<CM_COLS] = {0}, equal = r[0] == 0;
    for (int s = 1; s < (1<<n); ++s) {
        int k = cm_card(s);
        for (int rows = 1; k <= m && rows < (1<<m); ++rows) {
            if (cm_card(rows) != k) continue;
            i128 d = cm_det(v, n, rows, s);
            if (p ? (d % p != 0) : (d != 0)) {
                rank[s] = k;
                break;
            }
        }
        if (rank[s] == 0) {
            for (int a = s; a; a &= a-1) {
                int smaller = rank[s ^ cm_low(a)];
                if (rank[s] < smaller) rank[s] = smaller;
            }
        }
        equal &= (rank[s] == r[s]);
    }
    return equal;
}

static void check_representation(int n, const int *ranks, int rows, const int *entries, int p) {
    require(cm_matches(n, ranks, rows, entries, p), "column ranks disagree");
}

static void cm_tu(const char *name, const cm_matrix *a) {
    int hist[3] = {0}, eulerian = 0, count = 0;
    for (int rows = 1; rows < (1<<a->m); ++rows) {
        for (int cols = 1; cols < (1<<a->n); ++cols) {
            if (cm_card(rows) != cm_card(cols)) continue;
            i128 d = cm_det(a->v, a->n, rows, cols);
            require(-1 <= d && d <= 1, "nonunimodular minor");
            ++hist[(int)d+1];
            ++count;
            int odd_rows = 0, odd_cols = 0, sum = 0;
            for (int i = 0; i < a->m; ++i)
                for (int j = 0; j < a->n; ++j) {
                    if (!(rows & (1<<i)) || !(cols & (1<<j))) continue;
                    int entry = a->v[i*a->n+j];
                    if (entry) {
                        odd_rows ^= 1<<i;
                        odd_cols ^= 1<<j;
                        sum += entry;
                    }
                }
            if (!(odd_rows | odd_cols)) {
                ++eulerian;
                require(sum % 4 == 0, "Camion signing");
            }
        }
    }
    start("tu.%s", name);
    num(count);
    for (int j = 0; j < 3; ++j) num(hist[j]);
    num(eulerian);
    end();
}

/* Construct abstract examples before testing the proposed coordinates. */
static void cm_graph(int id, cm_matrix *a) {
    int n = cm_size[id];
    int vertices = id == CM_K4 ? 4 : id == CM_K5 ? 5 : id == CM_K33 ? 6 : 3;
    int x[CM_COLS], y[CM_COLS], e = 0;
    for (int i = 0; i < vertices; ++i) {
        for (int j = i+1; j < vertices; ++j) {
            if (id == CM_K33 && !(i < 3 && 3 <= j)) continue;
            int copies = (id == CM_FIG && i == 0 && j == 1) ? 2 : 1;
            for (int k = 0; k < copies; ++k) {
                require(e < n, "edge count overflow");
                x[e] = i;
                y[e] = j;
                ++e;
            }
        }
    }
    require(e == n, "edge count");
    for (int s = 0; s < (1<<n); ++s) {
        int label[6], rank = 0;
        for (int i = 0; i < vertices; ++i) label[i] = i;
        for (int j = 0; j < n; ++j) if (s & (1<<j)) {
            int left = label[x[j]], right = label[y[j]];
            if (left == right) continue;
            ++rank;
            for (int i = 0; i < vertices; ++i)
                if (label[i] == right) label[i] = left;
        }
        cm_r[id][s] = rank;
    }
    a->m = vertices-1;
    a->n = n;
    for (int j = 0; j < n; ++j) {
        a->v[x[j]*n+j] = 1;
        if (y[j] < a->m) a->v[y[j]*n+j] = -1;
    }
}

static void cm_binary_r10(cm_matrix *a) {
    /* Count null vectors supported in each subset by the subset zeta
       transform, independently of determinant computations. */
    int kernel[1024], col[10];
    a->m = 5;
    a->n = 10;
    for (int j = 0; j < 5; ++j) {
        int left = (j+4)%5, right = (j+1)%5;
        col[j] = 1<<j;
        col[j+5] = (1<<left) | (1<<j) | (1<<right);
        a->v[10*j+j] = 1;
        a->v[10*j+j+5] = -1;
        a->v[10*left+j+5] = a->v[10*right+j+5] = 1;
    }
    for (int s = 0; s < 1024; ++s) {
        int total = 0;
        for (int j = 0; j < 10; ++j)
            if (s & (1<<j)) total ^= col[j];
        kernel[s] = (total == 0);
    }
    for (int b = 1; b < 1024; b <<= 1)
        for (int s = b; s < 1024; ++s)
            if (s & b) kernel[s] += kernel[s^b];
    for (int s = 0; s < 1024; ++s) {
        require(cm_card(kernel[s]) == 1, "binary kernel size");
        cm_r[CM_R10][s] = cm_card(s) - cm_card(kernel[s]-1);
    }
}

static cm_matrix cm_pappus(int a, int b) {
    return (cm_matrix){3, 9, {
        0,0,0,1,1,1,1,a,a-1,
        1,1,1,0,0,0,1,b,b-1,
        0,1,a,0,1,b,1,a*b,a*b-1
    }};
}

static void cm_construct(int id, cm_matrix *a) {
    int n = cm_size[id], *r = cm_r[id];
    if (id == CM_FD || id == CM_NFD) {
        cm_dual(7, cm_r[id == CM_FD ? CM_F : CM_NF], r);
        *a = (cm_matrix){4,7,{
            -1,-1, 0,1,0,0,0,
            -1, 0,-1,0,1,0,0,
             0,-1,-1,0,0,1,0,
            -1,-1,-1,0,0,0,1
        }};
    } else if (id == CM_K33D) {
        cm_dual(9, cm_r[CM_K33], r);
        *a = (cm_matrix){4,9,{
            1,-1, 0,-1,1,0, 0,0,0,
            1, 0,-1,-1,0,1, 0,0,0,
            1,-1, 0, 0,0,0,-1,1,0,
            1, 0,-1, 0,0,0,-1,0,1
        }};
    } else if (id >= CM_K3 && id <= CM_K33) {
        cm_graph(id, a);
    } else if (id == CM_R10) {
        cm_binary_r10(a);
    } else if (id == CM_SUM) {
        for (int s = 0; s < (1<<n); ++s)
            r[s] = cm_r[CM_F][s & 127] + cm_r[CM_NF][s>>7];
    } else {
        /* Relaxing a circuit-hyperplane changes its rank alone. */
        int height = id == CM_V ? 4 : id <= CM_U25 ? 2 : 3;
        for (int s = 0; s < (1<<n); ++s) {
            int size = cm_card(s);
            r[s] = size < height ? size : height;
        }
        switch (id) {
        case CM_U24:
            *a = (cm_matrix){2,4,{1,0,1,1, 0,1,1,2}};
            break;
        case CM_U25:
            *a = (cm_matrix){2,5,{1,0,1,1,1, 0,1,1,2,3}};
            break;
        case CM_U35:
            *a = (cm_matrix){3,5,{-1,-1,1,0,0, -1,-2,0,1,0, -1,-3,0,0,1}};
            break;
        case CM_F:
        case CM_NF:
            /* 013,024,056,125,146,236 and, only in F7, 345. */
            r[11] = r[21] = r[97] = r[38] = r[82] = r[76] = 2;
            if (id == CM_F) r[56] = 2;
            *a = (cm_matrix){3,7,{1,0,0,1,1,0,1, 0,1,0,1,0,1,1, 0,0,1,0,1,1,1}};
            break;
        case CM_P:
        case CM_NP:
            /* 012,046,057,136,158,237,248,345 and the Pappus line 678. */
            r[7] = r[81] = r[161] = r[74] = r[290] = r[140] = r[276] = r[56] = 2;
            if (id == CM_P) {
                r[448] = 2;
                *a = cm_pappus(2, 3);
            }
            break;
        case CM_V:
            r[15] = r[51] = r[195] = r[60] = r[204] = 3;
            break;
        default:
            require(0, "unknown example");
        }
    }
}

/* A failed candidate alone never proves absence. The obstruction checks
   following the suite justify each exclusion over the five fields. */
static int cm_excluded(int id, int p) {
    switch (id) {
    case CM_U24: case CM_U25: case CM_U35: return p && p+1 < cm_size[id];
    case CM_F: case CM_FD: return p != 2;
    case CM_NF: case CM_NFD: return p == 2;
    case CM_P: return p == 2 || p == 3 || p == 5;
    case CM_NP: case CM_SUM: case CM_V: return 1;
    default: return 0;
    }
}

static void cm_fields(int id, const cm_matrix *a) {
    start("fields.%s", cm_name[id]);
    for (int j = 0; j < 5; ++j) {
        int yes = !cm_excluded(id, cm_char[j]);
        if (yes) {
            require(a->n == cm_size[id], "representation ground set");
            check_representation(a->n, cm_r[id], a->m, a->v, cm_char[j]);
        } else if (a->m) {
            require(!cm_matches(a->n, cm_r[id], a->m, a->v, cm_char[j]),
                    "unexpected representation");
        }
        num(yes);
    }
    end();
    if (a->m) {
        start("matrix.%s", cm_name[id]);
        num(a->m);
        num(a->n);
        for (int j = 0; j < a->m*a->n; ++j) num(a->v[j]);
        end();
    }
    if (id == CM_K4 || id == CM_K5 || id == CM_R10) cm_tu(cm_name[id], a);
}

static void cm_exclusions(void) {
    const int witnesses[][3] = {
        {CM_U25,0,16}, {CM_U35,1,0}, {CM_NF,8,66}, {CM_NFD,3,32},
        {CM_P,1,452}, {CM_NP,1,452}, {CM_V,5,136}, {CM_SUM,8<<7,127|(66<<7)}
    };
    int minor[CM_SETS];
    for (size_t i = 0; i < sizeof witnesses / sizeof *witnesses; ++i) {
        int id = witnesses[i][0], c = witnesses[i][1], d = witnesses[i][2];
        int k = cm_minor(cm_size[id], cm_r[id], c, d, minor);
        require(k == 4 && !memcmp(minor, cm_r[CM_U24], 16*sizeof(int)), "U24 minor");
        start("u24.%s", cm_name[id]);
        num(c);
        num(d);
        for (int s = 0; s < 16; ++s) num(minor[s]);
        end();
    }
    cm_dual(5, cm_r[CM_U35], minor);
    require(!memcmp(minor, cm_r[CM_U25], 32*sizeof(int)), "uniform dual");
    /* Five distinct projective points cannot fit on a line of size p+1
       in characteristics 2 and 3 over the specified prime fields. */
    for (int s = 1; s < 32; ++s)
        if (cm_card(s) <= 2) require(cm_r[CM_U25][s] == cm_card(s), "simple line");
    start("conflict");
    for (int i = 0; i < 2; ++i) {
        int d = i ? 127 : (127<<7);
        int k = cm_minor(14, cm_r[CM_SUM], 0, d, minor);
        require(k == 7 && !memcmp(minor, cm_r[i ? CM_NF : CM_F], 128*sizeof(int)),
                "incompatible restrictions");
        num(d);
    }
    end();
}

static void cm_characteristic(const cm_matrix *a) {
    /* Normalize the projective frame 0,1,2,6 to e1,e2,e3,(1,1,1).
       Each remaining column is forced by two distinct lines spanned
       by frame pairs. Only minor 345 distinguishes the characteristics. */
    const int pairs[] = {3, 5, 6};
    for (int id = CM_F; id <= CM_NF; ++id) {
        const int *r = cm_r[id];
        int frame = 71;
        for (int b = frame; b; b &= b-1)
            require(r[frame ^ cm_low(b)] == 3, "Fano frame");
        for (int j = 0; j < 3; ++j) {
            int x = 8<<j, pair = pairs[j];
            require(r[pair|x] == 2 && r[(frame^pair)|x] == 2, "Fano intersections");
        }
    }
    for (int s = 0; s < 128; ++s) {
        if (cm_card(s) != 3 || s == 56) continue;
        i128 d = cm_det(a->v, 7, 7, s);
        require(-1 <= d && d <= 1, "Fano primitive determinant");
        require((d != 0) == (cm_r[CM_F][s] == 3) && cm_r[CM_F][s] == cm_r[CM_NF][s],
                "Fano basis pattern");
    }
    i128 d = cm_det(a->v, 7, 7, 56);
    require(d == -2 && cm_r[CM_F][56] == 2 && cm_r[CM_NF][56] == 3, "characteristic");
    start("fano");
    num((long long)(d%2));
    num((long long)d);
    end();
}

static void cm_pappus_check(void) {
    /* Distinct points on lines 012 and 345 avoid their intersection.
       Normalize their parameters to (0,1,a), (0,1,b), respectively.
       For 6,7,8 require the defining lines to be distinct, hence the
       computed intersection columns are forced up to scale. */
    const int pairs[3][2] = {{17,10}, {33,12}, {34,20}};
    for (int id = CM_P; id <= CM_NP; ++id) {
        const int *r = cm_r[id];
        require(r[7] == 2 && r[56] == 2, "Pappus base lines");
        for (int x = 1; x < 64; x <<= 1) {
            require(r[(x < 8 ? 56 : 7) | x] == 3, "Pappus normalization");
            for (int y = 1; y < x; y <<= 1)
                require(r[x|y] == 2, "Pappus distinct points");
        }
        for (int k = 0; k < 3; ++k) {
            int u = pairs[k][0], v = pairs[k][1], point = 64<<k;
            require(r[u|v] == 3 && r[u|point] == 2 && r[v|point] == 2, "Pappus incidences");
        }
    }
    /* Determinants are integral polynomials of separate degree <= 3
       in a and b. Vanishing on four by four distinct integer arguments
       proves polynomial identities, valid in every commutative field. */
    for (int a = 2; a <= 5; ++a) for (int b = 2; b <= 5; ++b) {
        cm_matrix mat = cm_pappus(a,b);
        for (int k = 0; k < 3; ++k) for (int j = 0; j < 2; ++j)
            require(cm_det(mat.v, 9, 7, pairs[k][j]|(64<<k)) == 0, "intersection identity");
        require(cm_det(mat.v, 9, 7, 448) == 0, "Pappus identity");
    }
    require(cm_r[CM_P][448] == 2 && cm_r[CM_NP][448] == 3, "non-Pappus contradiction");
    start("pappus");
    for (int j = 0; j < 3; ++j) {
        int p = cm_char[j], tested = 0;
        for (int a = 2; a < p; ++a) for (int b = 2; b < p; ++b) {
            cm_matrix mat = cm_pappus(a,b);
            require(!cm_matches(9, cm_r[CM_P], 3, mat.v, p), "Pappus field search");
            ++tested;
        }
        num(tested);
    }
    num(2);
    num(3);
    end();
}

static void cm_ingleton(void) {
    const int *r = cm_r[CM_V];
    int a = 3, b = 12, c = 48, d = 192;
    int terms[10] = {a,b,a|b|c,a|b|d,c|d, a|b,a|c,a|d,b|c,b|d};
    int lhs = 0, rhs = 0, hyperplanes = 0;
    for (int s = 0; s < 256; ++s) if (cm_card(s) == 4 && r[s] == 3) {
        for (int e = 1; e < 256; e <<= 1) {
            if (s & e) require(r[s^e] == 3, "Vamos minimal dependence");
            else require(r[s|e] == 4, "Vamos maximal flat");
        }
        ++hyperplanes;
    }
    require(hyperplanes == 5, "Vamos circuit-hyperplanes");
    start("ingleton");
    num(a); num(b); num(c); num(d);
    for (int i = 0; i < 10; ++i) {
        int rank = r[terms[i]];
        if (i < 5) lhs += rank;
        else rhs += rank;
        num(rank);
    }
    require(lhs == 16 && rhs == 15, "Ingleton obstruction");
    num(lhs);
    num(rhs);
    end();
}

static void core_certify(void) {
    cm_matrix fano = {0};
    for (int id = 0; id < CM_COUNT; ++id) {
        cm_matrix a = {0};
        int n = cm_size[id], *r = cm_r[id];
        const char *name = cm_name[id];
        cm_construct(id, &a);
        if (id == CM_F) fano = a;
        cm_counts counts = cm_axioms(n, r);
        cm_dual_checks(n, r);
        if (id == CM_V) require(counts.bases == 65, "Vamos basis count");
        start("matroid.%s", name);
        num(n);
        num(r[(1<<n)-1]);
        num(counts.bases);
        num(counts.circuits);
        end();
        start("rank.%s", name);
        for (int s = 0; s < (1<<n); ++s) num(r[s]);
        end();
        cm_fields(id, &a);
        register_matroid(name, n, r);
    }
    cm_exclusions();
    cm_characteristic(&fano);
    cm_pappus_check();
    cm_ingleton();
}
