#include "verify.h"

#include <string.h>

/* Use faithful permutation actions for every product, including the eight
   signed quaternion units and the seven nonzero binary column vectors. */
enum { S3 = 1, D8, Q8, A4, S4, A5, S5, PSL, C4 };
enum { ORDER = 168, CLASSES = 7, POINTS = 8, RANKS = 40320 };
typedef unsigned char Action[POINTS];

typedef struct {
    int n, k, field;
    int degrees[CLASSES];
} Specification;

static const Specification specs[] = {
    [S3]  = {  6, 3, 0, {1, 1, 2}},
    [D8]  = {  8, 5, 0, {1, 1, 1, 1, 2}},
    [Q8]  = {  8, 5, 0, {1, 1, 1, 1, 2}},
    [A4]  = { 12, 4, 1, {1, 1, 1, 3}},
    [S4]  = { 24, 5, 0, {1, 1, 2, 3, 3}},
    [A5]  = { 60, 5, 2, {1, 3, 3, 4, 5}},
    [S5]  = {120, 7, 0, {1, 1, 4, 4, 5, 5, 6}},
    [PSL] = {168, 6, 3, {1, 3, 3, 6, 7, 8}},
    [C4]  = {  4, 4, 4, {1, 1, 1, 1}}
};

typedef struct {
    int n, k, center;
    unsigned char product[ORDER][ORDER];
    int inverse[ORDER], cls[ORDER], size[CLASSES], rep[CLASSES];
} Group;

static void permutations(Action *list, int *count, Action p, int d,
                         unsigned used, int depth, int even_only, int odd)
{
    if (depth == d) {
        if (!even_only || !odd) {
            check(*count < ORDER, "permutation bound");
            memcpy(list[(*count)++], p, (size_t)d);
        }
        return;
    }
    for (int x = 0; x < d; ++x) {
        if (used & (1u << x))
            continue;
        int parity = odd;
        for (int j = 0; j < depth; ++j)
            parity ^= p[j] > x;
        p[depth] = (unsigned char)x;
        permutations(list, count, p, d, used | (1u << x), depth + 1, even_only, parity);
    }
}

/* The index a + 4b denotes i^a j^b. Bit 1 is the sign. The unsigned
   unit labels 0,1,2,3 stand for 1,i,j,k, with cyclic positive products. */
static int quaternion(int a, int b)
{
    int x = (a >> 2) * 2 + (a & 1);
    int y = (b >> 2) * 2 + (b & 1);
    int sign = (a ^ b) & 2;
    if (x && y && y != 1 + x % 3)
        sign ^= 2;
    int z = x ^ y;
    return (z >> 1) * 4 + (z & 1) + sign;
}

static int actions(int id, Action *list, int expected)
{
    if (id == PSL) {
        int count = 0;
        for (int m = 0; m < 512; ++m) {
            Action p;
            int v;
            for (v = 1; v < 8; ++v) {
                int image = 0;
                for (int r = 0; r < 3; ++r) {
                    int bits = v & (m >> (6 - 3*r));
                    image |= ((bits ^ (bits >> 1) ^ (bits >> 2)) & 1) << r;
                }
                if (!image)
                    break;  /* nonzero kernel */
                p[v - 1] = (unsigned char)(image - 1);
            }
            if (v == 8) {
                check(count < expected, "GL enumeration bound");
                memcpy(list[count++], p, 7);
            }
        }
        check(count == expected, "GL order");
        return 7;
    }
    if (id == Q8 || id == D8 || id == C4) {
        int d = id == Q8 ? 8 : 4;
        for (int a = 0; a < expected; ++a)
            for (int b = 0; b < d; ++b)
                list[a][b] = (unsigned char)(id == Q8 ? quaternion(a, b)
                                           : (a + (a >= 4 ? 4 - b : b)) % 4);
        return d;
    }
    int d = id == S3 ? 3 : (id == S4 || id == A4 ? 4 : 5);
    int count = 0;
    Action p;
    permutations(list, &count, p, d, 0, 0, id == A4 || id == A5, 0);
    check(count == expected, "permutation order");
    return d;
}

/* Lehmer rank in S_d, bounded by 8! - 1. */
static int rank_action(const Action p, int d)
{
    int rank = 0;
    for (int i = 0; i < d; ++i) {
        rank *= d - i;
        for (int j = i + 1; j < d; ++j)
            rank += p[j] < p[i];
    }
    return rank;
}

static void multiplication(int id, Group *g)
{
    Action list[ORDER];
    int rank_to_id[RANKS] = {0};
    int d = actions(id, list, g->n);
    for (int a = 0; a < g->n; ++a) {
        unsigned seen = 0;
        for (int i = 0; i < d; ++i) {
            int x = list[a][i];
            check(x < d && !(seen & (1u << x)), "action is a permutation");
            seen |= 1u << x;
        }
        int r = rank_action(list[a], d);
        check(!rank_to_id[r], "duplicate action");
        rank_to_id[r] = a + 1;
    }
    for (int a = 0; a < g->n; ++a)
        for (int b = 0; b < g->n; ++b) {
            Action ab;
            for (int i = 0; i < d; ++i)
                ab[i] = list[a][list[b][i]];
            int x = rank_to_id[rank_action(ab, d)];
            check(x != 0, "group closure");
            g->product[a][b] = (unsigned char)(x - 1);
        }

    const unsigned char (*t)[ORDER] = g->product;
    int associative = 1;
    for (int a = 0; a < g->n; ++a) {
        check(t[0][a] == a && t[a][0] == a, "group identity");
        int inverse = -1;
        for (int b = 0; b < g->n; ++b) {
            if (!t[a][b] && !t[b][a]) {
                check(inverse < 0, "unique inverse");
                inverse = b;
            }
            for (int c = 0; c < g->n; ++c)
                associative &= t[t[a][b]][c] == t[a][t[b][c]];
        }
        check(inverse >= 0, "inverse exists");
        g->inverse[a] = inverse;
    }
    check(associative, "group associativity");
}

/* First label each element by the least index in its conjugacy orbit,
   then rank the resulting representatives by (size, index). */
static void classes(Group *g)
{
    int least[ORDER], sizes[ORDER] = {0};
    const unsigned char (*t)[ORDER] = g->product;
    for (int a = 0; a < g->n; ++a) {
        int m = a;
        for (int b = 0; b < g->n; ++b) {
            int x = t[t[b][a]][g->inverse[b]];
            if (x < m)
                m = x;
        }
        least[a] = m;
        ++sizes[m];
    }
    int count = 0;
    for (int a = 0; a < g->n; ++a) {
        if (!sizes[a])
            continue;
        int rank = 0;
        for (int b = 0; b < g->n; ++b)
            if (sizes[b] && (sizes[b] < sizes[a] || (sizes[b] == sizes[a] && b < a)))
                ++rank;
        check(rank < g->k && least[a] == a, "class indexing");
        g->rep[rank] = a;
        g->size[rank] = sizes[a];
        g->center += sizes[a] == 1;
        for (int x = 0; x < g->n; ++x)
            if (least[x] == a)
                g->cls[x] = rank;
        ++count;
    }
    check(count == g->k && g->rep[0] == 0, "class count and identity");
}

static void simplicity(const Group *g)
{
    /* A normal subgroup is a union of conjugacy classes containing 1.
       No proper nontrivial candidate here can satisfy Lagrange's theorem. */
    int full = (1 << g->k) - 1;
    for (int mask = 3; mask < full; mask += 2) {
        int order = 0;
        for (int j = 0; j < g->k; ++j)
            if ((mask >> j) & 1)
                order += g->size[j];
        check(g->n % order != 0, "simple group class sums");
    }
}

/* For matrices over F_7 every entry is in [0,6]. A dot product is at
   most 72. Base-seven codes order row-major tuples lexicographically. */
typedef struct { int a, b, c, d; } Matrix;

static int encode(Matrix x)
{
    return ((7*x.a + x.b)*7 + x.c)*7 + x.d;
}

static Matrix decode(int code)
{
    return (Matrix){code / 343, (code / 49) % 7, (code / 7) % 7, code % 7};
}

static Matrix negative(Matrix x)
{
    return (Matrix){(7-x.a)%7, (7-x.b)%7, (7-x.c)%7, (7-x.d)%7};
}

static Matrix matrix_product(Matrix x, Matrix y)
{
    return (Matrix){
        (x.a*y.a + x.b*y.c)%7, (x.a*y.b + x.b*y.d)%7,
        (x.c*y.a + x.d*y.c)%7, (x.c*y.b + x.d*y.d)%7
    };
}

static void isomorphism(const Group *g)
{
    /* Index both lifts by the same element of GL(3,2). */
    int image[2401] = {0}, count = 0;
    Matrix lift[ORDER];
    int seen[ORDER] = {0};
    begin("GISOM");
    for (int code = 0; code < 2401; ++code) {
        Matrix x = decode(code);
        int opposite = encode(negative(x));
        if (code >= opposite || (x.a*x.d - x.b*x.c + 42)%7 != 1)
            continue;
        wide index = number();
        check(index >= 0 && index < g->n, "isomorphism range");
        int i = (int)index;
        check(!seen[i], "isomorphism injectivity");
        seen[i] = 1;
        lift[i] = x;
        image[code] = image[opposite] = i + 1;
        ++count;
    }
    end();
    check(count == g->n, "PSL order");
    for (int i = 0; i < g->n; ++i)
        for (int j = 0; j < g->n; ++j) {
            Matrix p = matrix_product(lift[i], lift[j]);
            check(image[encode(p)] == g->product[i][j] + 1, "PSL quotient product");
        }

    /* Fixed generator images determine a unique map. Check generation
       by a breadth-first traversal of the two right translations. */
    const int generators[] = {1, 33};
    check(image[encode((Matrix){0,6,1,0})] == generators[0] + 1, "PSL inversion");
    check(image[encode((Matrix){1,1,0,1})] == generators[1] + 1, "PSL translation");
    int queue[ORDER] = {0};
    int tail = 1;
    memset(seen, 0, sizeof seen);
    seen[0] = 1;
    for (int head = 0; head < tail; ++head)
        for (int j = 0; j < 2; ++j) {
            int i = g->product[queue[head]][generators[j]];
            if (!seen[i]) {
                seen[i] = 1;
                queue[tail++] = i;
            }
        }
    check(tail == g->n, "PSL generators");
}

static void group_records(int id, const Group *g)
{
    begin("GROUP");
    expect(id);
    expect(g->n);
    expect(g->k);
    expect(g->center);
    expect(specs[id].field);
    end();
    begin("GPOWER");
    for (int x = 0; x < g->n; ++x)
        expect(g->product[x][x]);
    end();
    for (int x = 0; x < g->n; ++x) {
        begin("GMULT");
        expect(x);
        for (int y = 0; y < g->n; ++y)
            expect(g->product[x][y]);
        end();
    }
    for (int j = 0; j < g->k; ++j) {
        begin("GCLASS");
        expect(j);
        expect(g->size[j]);
        for (int x = 0; x < g->n; ++x)
            if (g->cls[x] == j)
                expect(x);
        end();
    }
}

/* A value is a + bu, with u^2 = trace*u - norm. The two roots need
   only be exchanged for complex conjugation in imaginary fields. */
typedef struct { wide a, b; } Value;
typedef struct { int trace, norm, imaginary; } Ring;
static const Ring rings[] = {
    {0, 0, 0}, { -1, 1, 1 }, { 1, -1, 0 }, { 1, 2, 1 }, { 0, 1, 1 }
};
typedef struct {
    Ring field;
    Value row[CLASSES][CLASSES];
} Characters;

static Value plus(Value x, Value y)
{
    return (Value){add(x.a, y.a), add(x.b, y.b)};
}

static Value scale(Value x, wide k)
{
    return (Value){mul(x.a, k), mul(x.b, k)};
}

static Value times(Ring f, Value x, Value y)
{
    wide bb = mul(x.b, y.b);
    wide a = sub(mul(x.a, y.a), mul(f.norm, bb));
    wide b = add(add(mul(x.a, y.b), mul(x.b, y.a)), mul(f.trace, bb));
    return (Value){a, b};
}

static Value bar(Ring f, Value x)
{
    if (!f.imaginary)
        return x;
    return (Value){add(x.a, mul(f.trace, x.b)), sub(0, x.b)};
}

static int equal(Value x, Value y)
{
    return x.a == y.a && x.b == y.b;
}

static int precedes(const Value *x, const Value *y, int k)
{
    if (x[0].a != y[0].a)
        return x[0].a < y[0].a;
    for (int j = 0; j < k; ++j) {
        if (x[j].a != y[j].a)
            return x[j].a > y[j].a;
        if (x[j].b != y[j].b)
            return x[j].b > y[j].b;
    }
    return 0;
}

static void read_characters(int id, const Group *g, Characters *t)
{
    int code = specs[id].field;
    t->field = rings[code];
    wide square_sum = 0;
    wide index = exact(g->n, g->center);
    for (int i = 0; i < g->k; ++i) {
        Value *row = t->row[i];
        begin("GCHAR");
        expect(i);
        for (int j = 0; j < g->k; ++j) {
            wide a = number();
            wide b = number();
            check(a >= -g->n && a <= g->n && b >= -g->n && b <= g->n,
                  "character coefficient range");
            check(code || b == 0, "integral character field");
            row[j] = (Value){a, b};
            if (!i)
                check(a == 1 && b == 0, "trivial character");
        }
        end();
        if (i)
            check(precedes(t->row[i - 1], row, g->k), "character row order");
        wide d = row[0].a;
        check(row[0].b == 0 && d == specs[id].degrees[i], "irreducible degree");
        check(g->n % d == 0 && index % d == 0, "degree divisibility");
        square_sum = add(square_sum, mul(d, d));
        for (int j = 0; j < g->k; ++j) {
            int inverse = g->cls[g->inverse[g->rep[j]]];
            check(equal(row[inverse], bar(t->field, row[j])), "inverse character");
        }
    }
    check(square_sum == g->n, "sum of degree squares");
}

static void orthogonality(const Group *g, const Characters *t)
{
    Ring f = t->field;
    for (int i = 0; i < g->k; ++i)
        for (int j = 0; j < g->k; ++j) {
            Value rows = {0, 0}, cols = {0, 0};
            for (int l = 0; l < g->k; ++l) {
                Value x = times(f, t->row[i][l], bar(f, t->row[j][l]));
                rows = plus(rows, scale(x, g->size[l]));
                cols = plus(cols, times(f, t->row[l][i], bar(f, t->row[l][j])));
            }
            check(rows.b == 0 && rows.a == (i == j ? g->n : 0), "row orthogonality");
            wide norm = i == j ? exact(g->n, g->size[i]) : 0;
            check(cols.b == 0 && cols.a == norm, "column orthogonality");
        }
}

static void constants(const Group *g, const Characters *t)
{
    Ring f = t->field;
    for (int a = 0; a < g->k; ++a)
        for (int b = 0; b < g->k; ++b) {
            wide counts[ORDER] = {0};
            for (int x = 0; x < g->n; ++x) {
                if (g->cls[x] != a)
                    continue;
                for (int y = 0; y < g->n; ++y) {
                    if (g->cls[y] != b)
                        continue;
                    int z = g->product[x][y];
                    counts[z] = add(counts[z], 1);
                }
            }
            begin("GCONST");
            expect(a);
            expect(b);
            for (int c = 0; c < g->k; ++c) {
                /* Use |G| as a common denominator for 1 / d_i. */
                Value sum = {0, 0};
                for (int i = 0; i < g->k; ++i) {
                    const Value *r = t->row[i];
                    Value x = times(f, times(f, r[a], r[b]), bar(f, r[c]));
                    sum = plus(sum, scale(x, exact(g->n, r[0].a)));
                }
                check(sum.b == 0, "rational class coefficient");
                wide num = mul(mul(g->size[a], g->size[b]), sum.a);
                wide k = exact(num, mul(g->n, g->n));
                check(k >= 0, "nonnegative class coefficient");
                for (int z = 0; z < g->n; ++z)
                    if (g->cls[z] == c)
                        check(counts[z] == k, "class product multiplicity");
                expect(k);
            }
            end();
        }
}

static void indicators(int id, const Group *g, const Characters *t)
{
    wide roots = 0, minus_one = 0;
    for (int x = 0; x < g->n; ++x) {
        roots = add(roots, g->product[x][x] == 0);
        minus_one = add(minus_one, g->product[x][x] == 2);
    }
    if (id == D8)
        check(roots == 6, "dihedral squares");
    if (id == Q8)
        check(roots == 2 && minus_one == 6, "quaternion squares");

    wide weighted = 0;
    begin("GFS");
    for (int i = 0; i < g->k; ++i) {
        const Value *r = t->row[i];
        Value total = {0, 0};
        for (int x = 0; x < g->n; ++x)
            total = plus(total, r[g->cls[g->product[x][x]]]);
        check(total.b == 0, "rational indicator");
        wide nu = exact(total.a, g->n);
        check(nu == -1 || nu == 0 || nu == 1, "indicator range");
        int target = 1;
        if (id == Q8 && r[0].a == 2)
            target = -1;
        if ((id == A4 && i && r[0].a == 1) || (id == PSL && r[0].a == 3)
            || (id == C4 && r[1].b))
            target = 0;
        check(nu == target, "representation type");
        weighted = add(weighted, mul(nu, r[0].a));
        expect(nu);
    }
    check(weighted == roots, "involution count");
    expect(roots);
    end();
}

void groups(void)
{
    Characters dihedral = {0};
    for (int id = S3; id <= C4; ++id) {
        Group g = {.n = specs[id].n, .k = specs[id].k};
        multiplication(id, &g);
        classes(&g);
        if (id == A5 || id == PSL)
            simplicity(&g);
        group_records(id, &g);
        Characters table = {0};
        read_characters(id, &g, &table);
        orthogonality(&g, &table);
        constants(&g, &table);
        indicators(id, &g, &table);
        if (id == PSL)
            isomorphism(&g);
        if (id == D8)
            dihedral = table;
        if (id == Q8)
            for (int i = 0; i < g.k; ++i)
                for (int j = 0; j < g.k; ++j)
                    check(equal(dihedral.row[i][j], table.row[i][j]), "D8 and Q8 table");
    }
}
