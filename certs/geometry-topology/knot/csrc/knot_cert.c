/* Independent, bounded integer verifier. Compile as one C11 translation unit. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
#include "mutation.h"
#include "seifert.h"

enum { N = 16, R = 128, W = 2*R+1, M = 3*N, CASES = 60 };
typedef int Matrix[M][M];
typedef struct {
    char name[24];
    int n, loose, width, word[N], pd[N][5], writhe, components, blocks;
    int faces, alt, reduced, linking[M][M], mirror, asymmetric, span;
    int det, sig, six, alex[41];
    I jones[W];
} Record;
static Record rows[CASES];

static const char *names[CASES] = {
    "0_1","3_1","4_1","5_1","5_2","6_1","6_2","6_3",
    "7_1","7_2","7_3","7_4","7_5","7_6","7_7",
    "8_1","8_2","8_3","8_4","8_5","8_6","8_7","8_8","8_9","8_10",
    "8_11","8_12","8_13","8_14","8_15","8_16","8_17","8_18","8_19","8_20","8_21",
    "10_132","10_129","Hopf","Whitehead","Borromean","Unlink3","11n34","11n42",
    "Hard9a","Hard9b","Hard9c","Hard10a","Hard10b","Hard10c","Hard10d",
    "Hard10e","Hard10f","Hard10g","Hard10h","Hard10i","Hard10j","Hard10k",
    "Hard10l","Hard10m"
};

/* Tokens are short nonempty ASCII strings. All input numbers are bounded
   before casting. Error exits deliberately differ from sanitizer exits. */
static char line[65536], *cursor;
static int record_no;
static void fail(int loc)
{
    fprintf(stderr, "rejected record %d at check %d\n", record_no, loc);
    exit(1);
}
#define CHECK(x) do { if (!(x)) fail(__LINE__); } while (0)

static char *token(void)
{
    char *start = cursor;
    while (*cursor && *cursor != ' ') ++cursor;
    CHECK(cursor > start && cursor - start < 32);
    if (*cursor) *cursor++ = 0;
    return start;
}
static void tag(const char *s) { CHECK(!strcmp(token(), s)); }
static int number(int lo, int hi)
{
    const char *s = token();
    int negative = *s == '-';
    s += negative;
    CHECK(*s && !(*s == '0' && (negative || s[1])));
    int x = 0;
    for (; *s; ++s) {
        CHECK(*s >= '0' && *s <= '9' && x <= 100000000);
        x = 10*x + (*s - '0');
    }
    if (negative) x = -x;
    CHECK(x >= lo && x <= hi);
    return x;
}
static void expect(int x) { (void)number(x, x); }

static void read_poly(int *dest, int radius)
{
    int count = number(1, 2*radius+1), last = -radius-1;
    for (int i = 0; i < count; ++i) {
        last = number(last+1, radius);
        int v = number(-1000000000, 1000000000);
        CHECK(v);
        dest[radius+last] = v;
    }
}

/* Each closed braid edge is labeled at its source crossing, left then
   right. Recover its destination from the next event on that rail. */
static int braid_check(Record *r)
{
    if (!r->width) return -1;
    int perm[N], touched[N] = {0}, visited[N] = {0}, width = r->width;
    for (int i = 0; i < width; ++i) perm[i] = i;
    for (int i = 0; i < r->n; ++i) {
        int g = r->word[i], k = abs(g)-1, *a = r->pd[i];
        CHECK(k >= 0 && k+1 < width && a[0] == (g > 0 ? 1 : -1));
        int tmp = perm[k];
        perm[k] = perm[k+1];
        perm[k+1] = tmp;
        for (int side = 0; side < 2; ++side) {
            int rail = k+side, e = 2*i+side+1, j = i;
            touched[rail] = 1;
            CHECK(a[g > 0 ? 3+side : 2+side] == e);
            do {
                j = (j+1) % r->n;
            } while (abs(r->word[j])-1 != rail && abs(r->word[j]) != rail);
            int right = rail == abs(r->word[j]);
            CHECK(r->pd[j][r->word[j] > 0 ? 2-right : 1+3*right] == e);
        }
    }
    int blank = 0, comp = 0;
    for (int i = 0; i < width; ++i) {
        blank += !touched[i];
        if (visited[i]) continue;
        ++comp;
        for (int j = i; !visited[j]; j = perm[j]) visited[j] = 1;
    }
    CHECK(blank == r->loose);
    return comp;
}

static int reverse_mirror(Record *r, int *walk)
{
    int n = 2*r->n;
    if (r->components != 1) return -1;
    for (int shift = 0; shift < n; ++shift) {
        int map[N+1] = {0}, ok = 1;
        for (int i = 0; i < n; ++i) {
            int x = walk[i], y = walk[n-1-(i+shift)%n], u = abs(x), v = abs(y);
            if (x*y >= 0 || (map[u] && map[u] != v) ||
                r->pd[u-1][0] != -r->pd[v-1][0]) ok = 0;
            map[u] = v;
        }
        if (ok) return shift;
    }
    return -1;
}

static void topology(Record *r)
{
    int n = r->n, in[2*N+1] = {0}, out[2*N+1] = {0}, mate[4*N];
    int owner[2*N+1] = {0}, group[N], seen[4*N] = {0}, walk[2*N];
    for (int i = 0; i < n; ++i) {
        int s = r->pd[i][0];
        CHECK(s == 1 || s == -1);
        r->writhe += s;
        group[i] = i;
        for (int j = 0; j < 4; ++j) {
            int e = r->pd[i][j+1];
            int *end = (j == 0 || j == 2-s) ? in : out;
            CHECK(!end[e]);
            end[e] = 4*i+j+1;
        }
    }
    r->blocks = n;
    for (int e = 1; e <= 2*n; ++e) {
        CHECK(in[e] && out[e]);
        int a = in[e]-1, b = out[e]-1;
        mate[a] = b;
        mate[b] = a;
        int x = group[a/4], y = group[b/4];
        if (x == y) continue;
        --r->blocks;
        for (int j = 0; j < n; ++j)
            if (group[j] == x) group[j] = y;
    }
    r->reduced = 1;
    for (int d = 0; d < 4*n; ++d) {
        if (seen[d]) continue;
        unsigned face = 0;
        ++r->faces;
        int h = d;
        do {
            CHECK(!seen[h]);
            seen[h] = 1;
            if (face & (1u << (h/4))) r->reduced = 0;
            face |= 1u << (h/4);
            int next = mate[h];
            h = (next & ~3) + ((next+1) & 3);
        } while (h != d);
    }
    /* Each connected rotation system has Euler characteristic at most 2. */
    CHECK(r->faces - n == 2*r->blocks);
    tag("G");
    r->components = number(1, M);
    int comp = 0, expected = braid_check(r);
    if (expected >= 0) CHECK(expected == r->components);
    r->alt = 1;
    for (int start = 1; start <= 2*n; ++start) {
        if (owner[start]) continue;
        ++comp;
        int len = number(1, 2*n), e = start, j = 0;
        do {
            CHECK(!owner[e] && j < len);
            owner[e] = comp;
            int h = in[e]-1;
            walk[j] = (h/4+1) * (h % 2 ? 1 : -1);
            expect(walk[j++]);
            e = r->pd[h/4][1+((h % 4)^2)];
        } while (e != start);
        CHECK(j == len);
        for (int i = 0; i < len; ++i)
            if (walk[i]*walk[(i+1)%len] > 0) r->alt = 0;
    }
    CHECK(comp + r->loose == r->components);
    for (int i = 0; i < r->loose; ++i) expect(0);
    r->mirror = reverse_mirror(r, walk);
    tag("E");
    expect(r->blocks); expect(r->faces); expect(r->alt); expect(r->reduced); expect(r->writhe);
    tag("LK");
    for (int i = 0; i < n; ++i) {
        int *a = r->pd[i], x = owner[a[1]]-1, y = owner[a[2]]-1;
        if (x != y) {
            r->linking[x][y] += a[0];
            r->linking[y][x] += a[0];
        }
    }
    for (int i = 0; i < r->components; ++i)
        for (int j = i+1; j < r->components; ++j) {
            CHECK(r->linking[i][j] % 2 == 0);
            expect(r->linking[i][j]/2);
        }
}

/* Trace each state by alternating an edge involution and a local pairing.
   delta^k is expanded by a binomial recurrence. At most 16 crossings and
   16 loose circles give k <= 47 and total L1 norm <= 2^63. */
static void bracket(int n, int pd[][5], int loose, I *br)
{
    int last[2*N+1] = {0}, edge[4*N] = {0};
    for (int h = 0; h < 4*n; ++h) {
        int e = pd[h/4][1+h%4];
        if (last[e]) {
            int p = last[e]-1;
            edge[p] = h;
            edge[h] = p;
        } else last[e] = h+1;
    }
    for (unsigned s = 0; s < (1u << n); ++s) {
        uint64_t used = 0;
        int circles = loose;
        for (int i = 0; i < 4*n; ++i) {
            if ((used >> i) & 1u) continue;
            ++circles;
            int j = i;
            do {
                int k = j ^ (((s >> (j/4)) & 1u) ? 1 : 3);
                used |= (UINT64_C(1) << j) | (UINT64_C(1) << k);
                j = edge[k];
            } while (j != i);
        }
        int power = circles-1;
        int e = n - 2*__builtin_popcount(s) + 2*power;
        I v = (power & 1) ? -1 : 1;
        for (int k = 0; k <= power; ++k) {
            CHECK(abs(e) <= R);
            br[R+e] += v;
            e -= 4;
            v = v*(power-k)/(k+1);
        }
    }
}

static int trivial(int n, int pd[][5])
{
    I br[W] = {0};
    int wr = 0;
    for (int i = 0; i < n; ++i) wr += pd[i][0];
    bracket(n, pd, !n, br);
    br[R+3*wr] -= (n & 1) ? -1 : 1;
    for (int i = 0; i < W; ++i) if (br[i]) return 0;
    return 1;
}
#include "moves.h"

static void polynomials(Record *r)
{
    tag("D"); expect(-1); expect(-1);
    int supplied[W] = {0}, normalized[W] = {0};
    tag("BR"); read_poly(supplied, R);
    tag("J"); read_poly(normalized, R);
    I br[W] = {0};
    bracket(r->n, r->pd, r->loose, br);
    for (int e = -R; e <= R; ++e) {
        CHECK(br[R+e] == supplied[R+e]);
        if (!br[R+e]) continue;
        int k = 3*r->writhe - e;
        CHECK(k % 2 == 0 && abs(k/2) <= R);
        r->jones[R+k/2] = r->n % 2 ? -br[R+e] : br[R+e];
    }
    int lo = R, hi = -R;
    I one = 0, minus = 0;
    for (int k = -R; k <= R; ++k) {
        I v = r->jones[R+k];
        CHECK(v == normalized[R+k]);
        if (!v) continue;
        if (k < lo) lo = k;
        hi = k;
        if (v != r->jones[R-k]) r->asymmetric = 1;
        if (r->components == 1) {
            CHECK(k % 2 == 0);
            one += v;
            minus += k % 4 ? -v : v;
        }
    }
    int extent = hi-lo;
    CHECK(extent >= 0 && extent % 2 == 0);
    r->span = extent/2;
    if (r->blocks + r->loose == 1) {
        CHECK(r->span <= r->n);
        if (r->reduced && r->alt) CHECK(r->span == r->n);
    }
    CHECK(r->mirror < 0 || !r->asymmetric);
    tag("T");
    expect(r->span); expect(r->asymmetric); expect(r->mirror);
    r->det = number(0, 1000000000);
    if (r->components == 1) CHECK(one == 1 && (minus == r->det || minus == -r->det));
}

/* Bareiss determinant. Bound every intermediate before division, even
   for an adversarial certificate carrying huge, nonunimodular matrices. */
static int unimodular(int n, Matrix input)
{
    I a[M][M], divisor = 1;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) a[i][j] = input[i][j];
    for (int h = 0; h < n-1; ++h) {
        int i = h;
        while (i < n && !a[i][h]) ++i;
        if (i == n) return 0;
        if (i != h)
            for (int j = h; j < n; ++j) {
                I t = a[i][j];
                a[i][j] = a[h][j];
                a[h][j] = t;
            }
        for (i = h+1; i < n; ++i)
            for (int j = h+1; j < n; ++j) {
                I x, y, z;
                if (__builtin_mul_overflow(a[h][h], a[i][j], &x) ||
                    __builtin_mul_overflow(a[i][h], a[h][j], &y) ||
                    __builtin_sub_overflow(x, y, &z)) return 0;
                if (z < -((I)1 << 125) || z > ((I)1 << 125) || z % divisor) return 0;
                a[i][j] = z/divisor;
            }
        divisor = a[h][h];
    }
    I magnitude = a[n-1][n-1] < 0 ? -a[n-1][n-1] : a[n-1][n-1];
    return magnitude == 1;
}

static void fox(Record *r)
{
    const int primes[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    int link[2*N+1] = {0}, back[2*N+1] = {0}, col[2*N+1] = {0};
    for (int i = 0; i < r->n; ++i) {
        int *p = r->pd[i];
        link[p[3-p[0]]] = p[3+p[0]];
        back[p[3+p[0]]] = p[3-p[0]];
    }
    int n = 0;
    for (int i = 1; i <= 2*r->n; ++i) {
        if (col[i]) continue;
        ++n;
        for (int j = i; j && !col[j]; j = link[j]) col[j] = n;
        for (int j = back[i]; j && !col[j]; j = back[j]) col[j] = n;
    }
    n += r->loose;
    CHECK(n >= 1 && n <= M && n >= r->n);
    Matrix m = {{0}}, u, v;
    for (int i = 0; i < r->n; ++i) {
        int *p = r->pd[i];
        ++m[i][col[p[1]]-1];
        ++m[i][col[p[3]]-1];
        m[i][col[p[4]]-1] -= 2;
    }
    int dims[12], diagonal[M];
    tag("P");
    for (int k = 0; k < 12; ++k) dims[k] = number(1, n);
    tag("S"); expect(n);
    I determinant = 1;
    for (int i = 0; i < n; ++i) {
        int d = diagonal[i] = number(0, 1000000000);
        if (i && d) CHECK(diagonal[i-1] && d % diagonal[i-1] == 0);
        if (i+1 < n) determinant *= d;
        CHECK(determinant <= 1000000000);
    }
    CHECK(diagonal[n-1] == 0 && determinant == r->det);
    for (int k = 0; k < 12; ++k) {
        int nullity = 0;
        for (int i = 0; i < n; ++i) nullity += diagonal[i] % primes[k] == 0;
        CHECK(nullity == dims[k]);
    }
    CHECK((dims[1] > 1) == (r->det % 3 == 0));
    tag("U");
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) u[i][j] = number(-1000000, 1000000);
    tag("V");
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) v[i][j] = number(-1000000, 1000000);
    CHECK(unimodular(n, u) && unimodular(n, v));
    for (int i = 0; i < n; ++i) {
        I row[M] = {0};
        for (int j = 0; j < n; ++j)
            for (int k = 0; k < n; ++k) row[j] += (I)m[k][j]*u[i][k];
        for (int j = 0; j < n; ++j) {
            I x = 0;
            for (int k = 0; k < n; ++k) x += row[k]*v[k][j];
            CHECK(x == (i == j ? diagonal[i] : 0));
        }
    }
}

static void knot_surface(Record *r)
{
    tag("F");
    int d = number(0, r->n), matrix[20][20] = {{0}}, conway[41] = {0};
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j) matrix[i][j] = number(-32, 32);
    tag("A"); read_poly(r->alex, 20);
    tag("C"); read_poly(conway, 20);
    tag("SIG"); r->sig = number(-d, d);
    CHECK(surface(r->n, r->pd, d, matrix, r->alex, conway, r->sig));
    I special = 0;
    for (int i = 0; i < 41; ++i) special += i % 2 ? -r->alex[i] : r->alex[i];
    CHECK((special < 0 ? -special : special) == r->det);
}

static void anchor_braid(Record *r, int width, int len, const int *word)
{
    CHECK(r->width == width && r->n == len);
    for (int i = 0; i < len; ++i) CHECK(r->word[i] == word[i]);
}
/* Odd-even visit partners in the reference traversal. The names of
   table knots are input data. Do not infer them from a polynomial. */
static void partners(int id, Record *r)
{
    static const char *codes[38] = {
        "", "231", "2341", "34512", "24513", "246513", "245613", "245163",
        "4567123", "2576143", "3567124", "3567214", "2567143", "2461735", "2456173",
        "25876143", "25678134", "36587214", "35687214", "34617825", "25786143",
        "25671834", "24618735", "35678214", "24617835", "25678143", "24751836",
        "25671843", "24571836", "24617385", "34762815", "34672815", "34567812",
        "", "24617385", "24617385", "246183A957", "2471893A65"
    };
    if (id >= 38 || !*codes[id]) return;
    CHECK(!r->width && r->n == (int)strlen(codes[id]));
    int flips = (id == 34 || id == 36) ? 11 : id == 35 ? 36 : id == 37 ? 79 : 0;
    for (int i = 0; i < r->n; ++i) {
        int *p = r->pd[i], x = 2*i+1;
        char c = codes[id][i];
        int y = 2*(c == 'A' ? 10 : c-'0');
        if ((flips >> i) & 1) {
            int tmp = x;
            x = y;
            y = tmp;
        }
        CHECK(p[1] == x && p[3] == 1+x%(2*r->n));
        CHECK(p[3-p[0]] == y && p[3+p[0]] == 1+y%(2*r->n));
        if (!i) CHECK(p[0] == (flips % 2 ? -1 : 1));
    }
}

static void parse(Record *r, int which)
{
    tag("K");
    char *label = token();
    int id = 0;
    while (id < CASES && strcmp(names[id], label)) ++id;
    CHECK(which < 0 ? (id < CASES || !strcmp(label, "custom")) : id == which);
    strcpy(r->name, label);
    r->n = number(0, N);
    r->loose = number(0, N);
    CHECK(r->n + r->loose);
    r->width = number(0, N);
    if (r->width)
        for (int i = 0; i < r->n; ++i) r->word[i] = number(1-r->width, r->width-1);
    tag("PD");
    for (int i = 0; i < r->n; ++i) {
        r->pd[i][0] = number(-1, 1);
        for (int j = 1; j <= 4; ++j) r->pd[i][j] = number(1, 2*r->n);
    }
    topology(r);
    partners(id, r);
    polynomials(r);
    fox(r);
    if (r->components == 1) knot_surface(r);
    if (id == 0) anchor_braid(r, 1, 0, NULL);
    if (id == 33) anchor_braid(r, 3, 8, (int[]){1,2,1,2,1,2,1,2});
    if (id == 38) anchor_braid(r, 2, 2, (int[]){1,1});
    if (id == 39) anchor_braid(r, 3, 5, (int[]){1,-2,1,-2,-2});
    if (id == 40) anchor_braid(r, 3, 6, (int[]){1,-2,1,-2,1,-2});
    if (id == 41) anchor_braid(r, 3, 0, NULL);
    if (id == 42) anchor_braid(r, 4, 11, (int[]){-1,-1,2,-1,2,-1,3,-2,-2,3,3});
    if (id < 38 || id == 42 || id == 43) {
        CHECK(r->components == 1);
        CHECK(r->n == (id < 36 ? label[0]-'0' : id < 38 ? 10 : 11));
        CHECK(r->alt == (id < 33));
        if (id < 36) CHECK(r->reduced);
    }
    tag("X");
    if (id == 22 || id == 37 || id == 42 || id == 43) {
        r->six = six_cycles(r->n, r->pd);
        CHECK(r->six > 0);
    }
    expect(r->six);
    tag("H");
    if (id >= 44 && id < CASES) {
        int len = number(6, 32), proof[32];
        for (int i = 0; i < len; ++i) proof[i] = number(-1, 4095);
        CHECK(r->n == (id < 47 ? 9 : 10) && r->components == 1);
        CHECK(locked_path(r->n, r->pd, proof, len));
        CHECK(!r->sig && r->det == 1 && r->alex[20] == 1);
        for (int i = 0; i < 41; ++i) CHECK(i == 20 || !r->alex[i]);
    } else expect(0);
    tag("END");
    CHECK(!*cursor);
}

static void compare(void)
{
    for (int i = 0; i < 36; ++i)
        for (int j = 0; j < i; ++j) {
            int equal = 1, reverse = 1;
            for (int k = 0; k < W; ++k) {
                equal &= rows[i].jones[k] == rows[j].jones[k];
                reverse &= rows[i].jones[k] == rows[j].jones[W-1-k];
            }
            CHECK(!equal && !reverse);
        }
    CHECK(rows[1].asymmetric && rows[3].asymmetric && rows[33].span == 5);
    CHECK(rows[2].mirror >= 0 && rows[7].mirror >= 0 && rows[31].mirror >= 0);
    CHECK(rows[38].linking[0][1] == 2 && !rows[39].linking[0][1]);
    Record *b = &rows[40];
    CHECK(b->components == 3 && rows[41].components == 3);
    for (int i = 0; i < 3; ++i) {
        int pos = i, exponent = 0;
        for (int j = 0; j < b->n; ++j) {
            int g = b->word[j], k = abs(g)-1;
            if (pos == k) ++pos;
            else if (pos == k+1) --pos;
            else exponent += g > 0 ? 1 : -1;
        }
        CHECK(pos == i && exponent == 0);
        for (int j = 0; j < i; ++j) CHECK(!b->linking[i][j]);
    }
    CHECK(memcmp(b->jones, rows[41].jones, sizeof b->jones));
    int pairs[][2] = {{3,36}, {22,37}, {42,43}};
    for (int k = 0; k < 3; ++k) {
        Record *x = &rows[pairs[k][0]], *y = &rows[pairs[k][1]];
        CHECK(!memcmp(x->jones, y->jones, sizeof x->jones));
        CHECK(!memcmp(x->alex, y->alex, sizeof x->alex));
        CHECK(k ? x->six != y->six : x->sig != y->sig);
    }
    /* Jones is multiplicative under connected sum. Check the other
       small collision by squaring the figure-eight polynomial. */
    I square[W] = {0};
    for (int i = -R; i <= R; ++i)
        for (int j = -R; j <= R; ++j) {
            I value = rows[2].jones[R+i]*rows[2].jones[R+j];
            if (!value) continue;
            CHECK(abs(i+j) <= R);
            square[R+i+j] += value;
        }
    CHECK(!memcmp(square, rows[23].jones, sizeof square));
    int different = 0;
    for (int i = 0; i <= 80; ++i) {
        I sum = 0;
        for (int j = 0; j <= 40; ++j)
            if (i >= j && i-j <= 40) sum += (I)rows[2].alex[j]*rows[2].alex[i-j];
        different |= sum != (i >= 20 && i <= 60 ? rows[23].alex[i-20] : 0);
    }
    CHECK(different);
    CHECK(half_turn(rows[42].pd, rows[43].pd));
    for (int i = 0; i < 41; ++i) CHECK(rows[42].alex[i] == (i == 20));
}

int main(int argc, char **argv)
{
    int single = argc == 3 && !strcmp(argv[1], "--one");
    int extra = argc == 3 && !strcmp(argv[1], "--eleven");
    if (argc != 2 && !single && !extra) {
        fputs("usage: knot_cert [--one|--eleven] FILE\n", stderr);
        return 2;
    }
    const char *path = argv[argc-1];
    FILE *f = !strcmp(path, "-") ? stdin : fopen(path, "rb");
    if (!f) return 2;
    int count = extra ? 66 : single ? 1 : CASES;
    for (int i = 0; i < count; ++i) {
        record_no = i+1;
        size_t used = 0;
        int c;
        while ((c = getc(f)) != '\n') {
            CHECK(c >= 32 && c <= 126 && used+1 < sizeof line);
            line[used++] = (char)c;
        }
        CHECK(used && line[used-1] != ' ');
        line[used] = 0;
        cursor = line;
        if (extra) {
            CHECK(eleven_line(line));
        } else parse(&rows[i], single ? -1 : i);
    }
    CHECK(getc(f) == EOF && !ferror(f));
    if (!single && !extra) compare();
    CHECK(!fclose(f));
    printf("verified %d records\n", count);
    return 0;
}
