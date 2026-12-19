/* Independent certificate reader. Build with C11 and link against GMP. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <gmp.h>

enum { CAP = 58, WIDTH = 32768, BITS = 1024 };
static mpz_t work[CAP][CAP], minor[CAP+1], tmp, scratch, claimed;
static int gram[CAP][CAP];
static char line[WIDTH];
static size_t lineno;

static void need(bool ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "check failed at line %zu (%s)\n", lineno, why);
        exit(EXIT_FAILURE);
    }
}

/* Symmetric fraction-free elimination on the expanded matrix. At step k
   the pivot is the order k+1 leading principal minor after simultaneously
   permuting rows and columns to put even zero-based indices first. */
static void eliminate(int n) {
    int order[CAP], pos = 0;
    for (int parity = 0; parity < 2; ++parity)
        for (int i = parity; i < n; i += 2)
            order[pos++] = i;
    mpz_set_ui(minor[0], 1);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            need(gram[i][j] == gram[j][i], "asymmetry");
            need(i == j ? gram[i][i] == n : abs(gram[i][j]) < n, "Gram range");
            mpz_set_si(work[i][j], gram[order[i]][order[j]]);
        }
    }
    for (int k = 0; k < n; ++k) {
        mpz_set(minor[k+1], work[k][k]);
        need(mpz_sgn(minor[k+1]) > 0, "nonpositive leading minor");
        for (int i = k+1; i < n; ++i) {
            for (int j = k+1; j <= i; ++j) {
                mpz_mul(tmp, work[i][j], minor[k+1]);
                mpz_submul(tmp, work[i][k], work[j][k]);
                need(mpz_divisible_p(tmp, minor[k]), "inexact elimination");
                mpz_divexact(work[i][j], tmp, minor[k]);
            }
        }
    }
}

/* Strong primality tests to the first twelve prime bases are conclusive
   below 2^64. See Sorenson and Webster, https://arxiv.org/abs/1509.00864 */
_Static_assert(ULONG_MAX == UINT64_MAX, "64-bit unsigned long required");

static unsigned long mulmod(unsigned long a, unsigned long b, unsigned long p) {
    return (unsigned __int128)a * b % p;
}

static bool prime(unsigned long p) {
    const unsigned bases[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    if (p < 2)
        return false;
    for (size_t j = 0; j < sizeof bases / sizeof *bases; ++j)
        if (p % bases[j] == 0)
            return p == bases[j];
    unsigned long d = p-1;
    int k = 0;
    while ((d & 1) == 0) {
        ++k;
        d >>= 1;
    }
    for (size_t j = 0; j < sizeof bases / sizeof *bases; ++j) {
        unsigned long a = bases[j], x = 1;
        for (unsigned long exp = d; exp; exp >>= 1) {
            if (exp & 1)
                x = mulmod(x, a, p);
            a = mulmod(a, a, p);
        }
        if (x == 1 || x == p-1)
            continue;
        for (int i = 1; i < k && x != p-1; ++i)
            x = mulmod(x, x, p);
        if (x != p-1)
            return false;
    }
    return true;
}

/* Pivot i has square class D_(i-1) D_i for the minors of the permuted
   basis. The j-th bit of each mask is the corresponding character of
   pivot j. XOR the masks for all pairs j<i whose Hilbert symbol is -1.
   V encodes valuation parity. E encodes a nonsquare unit at odd p or
   (u-1)/2 at 2. W encodes (u^2-1)/8 at 2. */
static int hasse(int n, unsigned long p) {
    uint64_t V = 0, E = 0, W = 0, flips = 0;
    unsigned v = 0, e = 0, w = 0;
    for (int i = 0; i < n; ++i) {
        unsigned b = 0, f, z = 0;
        if (p == 2) {
            mp_bitcnt_t val = mpz_scan1(minor[i+1], 0);
            b = val & 1;
            mpz_tdiv_q_2exp(tmp, minor[i+1], val);
            unsigned u = mpz_get_ui(tmp) & 7;
            f = (u >> 1) & 1;
            z = (u == 3 || u == 5);
            if (v != b) flips ^= W;
            if (e != f) flips ^= E;
            if (w != z) flips ^= V;
        } else {
            mpz_set(tmp, minor[i+1]);
            while (mpz_divisible_ui_p(tmp, p)) {
                b ^= 1;
                mpz_divexact_ui(tmp, tmp, p);
            }
            f = mpz_kronecker_ui(tmp, p) < 0;
            if (v != b) flips ^= (p % 4 == 3 ? E ^ V : E);
            if (e != f) flips ^= V;
        }
        V |= (uint64_t)(v ^ b) << i;
        E |= (uint64_t)(e ^ f) << i;
        W |= (uint64_t)(w ^ z) << i;
        v = b;
        e = f;
        w = z;
    }
    int sign = 1;
    while (flips) {
        flips &= flips-1;
        sign = -sign;
    }
    return sign;
}

/* Canonical byte input. Reject embedded NUL, CR, extra delimiters,
   unterminated lines, nondecimal numerals and integer overflow. */
static bool read_line(FILE *in) {
    ++lineno;
    size_t len = 0;
    int c;
    while ((c = fgetc(in)) != EOF) {
        if (c == '\n') {
            need(len > 0, "empty record");
            line[len] = '\0';
            return true;
        }
        need(c >= 32 && c <= 126 && len < WIDTH-1, "line format");
        line[len++] = (char)c;
    }
    need(!ferror(in) && len == 0, "truncated input");
    return false;
}

static char *field(char **cur, char sep) {
    char *start = *cur;
    need(start && *start, "missing field");
    char *end = strchr(start, sep);
    if (end) {
        need(end != start, "empty field");
        *end = '\0';
        *cur = end+1;
    } else {
        *cur = NULL;
    }
    return start;
}

static void decimal(const char *s) {
    need(*s && (*s != '0' || !s[1]), "integer spelling");
    for (; *s; ++s)
        need(*s >= '0' && *s <= '9', "decimal digits");
}

static unsigned long number(const char *s, unsigned long hi) {
    decimal(s);
    unsigned long result = 0;
    for (; *s; ++s) {
        unsigned digit = *s - '0';
        need(digit <= hi && result <= (hi-digit)/10, "integer range");
        result = result * 10 + digit;
    }
    return result;
}

static void natural(const char *s) {
    decimal(s);
    need(strlen(s) <= 128 && mpz_set_str(claimed, s, 10) == 0, "large integer");
}

static bool target(int n) {
    return n == 15 || n == 19 || n == 22 || n == 23 || n == 27 || n == 34;
}

/* Pack the columns of a claimed witness, then recover X^t X from
   Hamming distances. This works for both determinant signs. */
static void witness(char *s) {
    int n = (int)number(field(&s,' '), CAP);
    natural(field(&s,' '));
    need(target(n) && s && strlen(s) == (size_t)n*n, "witness dimensions");
    uint64_t col[CAP] = {0};
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            char c = s[i*n+j];
            need(c == '+' || c == '-', "sign alphabet");
            col[j] = (col[j] << 1) + (c == '-');
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            uint64_t x = col[i] ^ col[j];
            int g = n;
            while (x) {
                x &= x-1;
                g -= 2;
            }
            gram[i][j] = g;
        }
    }
    eliminate(n);
    mpz_mul(tmp, claimed, claimed);
    mpz_mul_2exp(tmp, tmp, 2*(n-1));
    need(mpz_cmp(minor[n], tmp) == 0, "normalized witness determinant");
}

/* Expand the baseline and apply the ordered list of replacements. */
static void expand(int n, char *parts, char *edits) {
    int block[CAP], used = 0, count = 0, prev = n;
    while (parts) {
        int size = (int)number(field(&parts, ','), prev);
        need(size > 0 && used + size <= n, "part size");
        for (int k = 0; k < size; ++k)
            block[used++] = count;
        prev = size;
        ++count;
    }
    need(used == n && (n % 2 || count == 2), "partition shape");
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            bool same = block[i] == block[j];
            int g = n % 2 ? (same ? 3 : -1) : (same ? 2 : 0);
            gram[i][j] = i == j ? n : g;
        }
    }
    if (strcmp(edits, "-") == 0)
        return;
    prev = -1;
    while (edits) {
        char *t = field(&edits, ',');
        int i = (int)number(field(&t, ':'), n-1);
        int j = (int)number(field(&t, ':'), n-1);
        need(i < j && i*n+j > prev && t, "edit order or shape");
        prev = i*n+j;
        bool negative = *t == '-';
        int val = (int)number(t + negative, n-1);
        if (negative) {
            need(val > 0, "negative zero");
            val = -val;
        }
        int delta = val - gram[i][j];
        need(delta != 0 && delta % 4 == 0, "edit value or congruence");
        gram[i][j] = gram[j][i] = val;
    }
}

/* Necessary row tests for an unedited odd Gram. Set d=n-3, b_i=d+4r_i,
   L=lcm b_i, c_i=L/b_i and h=L-sum c_i r_i. If s,t are the block sums
   of sign rows v,w and F(s)=sum c_i s_i, the scaled inverse pairing is

   d L h v G^{-1} w^t = L h (v.w) - 4 h sum c_i s_i t_i + d F(s) F(t).

   Bounds below are checked fail-closed. For n<=27 and L<=10^6, we have
   0<h<=L, |F|<=3L and sum c_i |s_i t_i| <= 61L. */
enum { ODD = 27, ROW_LIMIT = 32768, L_LIMIT = 1000000 };
struct shape {
    int n, k;
    int size[ODD];
    int64_t c[ODD], h, L;
};
struct row {
    int8_t s[ODD];
    int64_t F;
};
static struct row pool[ROW_LIMIT];

static int gcd_int(int a, int b) {
    while (b) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static void types(const struct shape *q, int i, struct row *v, int64_t quad,
                  int *count) {
    if (i == q->k) {
        int64_t test = q->h * (3*q->L - 4*quad) + (q->n-3)*v->F*v->F;
        if (test == 0) {
            need(*count < ROW_LIMIT, "row capacity");
            pool[(*count)++] = *v;
        }
        return;
    }
    int r = q->size[i];
    int lo = i && r == q->size[i-1] ? v->s[i-1] : -r;
    for (int x = lo; x <= r; x += 2) {
        v->s[i] = x;
        v->F += q->c[i]*x;
        types(q, i+1, v, quad + q->c[i]*x*x, count);
        v->F -= q->c[i]*x;
    }
}

/* Permute w within equal sizes, leaving w sorted where v is constant.
   For sums x,y in one block of size r, feasible ordinary dot products
   run from |x+y|-r to r-|x-y| in steps of 4 by binary intersection. */
static bool pairing(const struct shape *q, const struct row *v, const struct row *w,
                    int i, uint32_t used, int last, int64_t mixed, int lo, int hi) {
    if (i == q->k) {
        int64_t num = 4*q->h*mixed - (q->n-3)*v->F*w->F;
        int64_t den = q->L*q->h;
        if (num % den)
            return false;
        int64_t dot = num / den;
        return dot > -q->n && dot < q->n && dot % 2 &&
               lo <= dot && dot <= hi && (dot-lo) % 4 == 0;
    }
    int r = q->size[i], x = v->s[i];
    int prev = -ODD-1;
    for (int j = 0; j < q->k; ++j) {
        uint32_t mask = UINT32_C(1) << j;
        if (q->size[j] != r || (used & mask))
            continue;
        int y = w->s[j];
        if (y == prev || (i && r == q->size[i-1] && x == v->s[i-1] && y < last))
            continue;
        prev = y;
        if (pairing(q, v, w, i+1, used | mask, y, mixed + q->c[i]*x*y,
                    lo + abs(x+y) - r, hi + r - abs(x-y)))
            return true;
    }
    return false;
}

static void parity(int n, const char *parts) {
    need(n <= ODD, "odd order bound");
    struct shape q = {.n = n, .L = 1};
    int goal[ODD+1] = {0}, low[ODD+1], high[ODD+1] = {0};
    goal[0] = -n*n;
    for (int i = 0; i < n; ) {
        int end = i+1;
        while (end < n && gram[i][end] == 3)
            ++end;
        int r = end-i, b = n-3+4*r;
        goal[0] += r*b;
        goal[r] += r*(n-3+3*r);
        q.L *= b / gcd_int((int)q.L, b);
        need(q.L <= L_LIMIT, "denominator bound");
        q.size[q.k++] = r;
        i = end;
    }
    q.h = q.L;
    for (int i = 0; i < q.k; ++i) {
        q.c[i] = q.L / (n-3+4*q.size[i]);
        q.h -= q.size[i]*q.c[i];
    }
    need(q.h > 0, "Schur denominator");
    int count = 0, compatible = 0;
    struct row current = {0};
    types(&q, 0, &current, 0, &count);
    for (int j = 0; j <= n; ++j)
        low[j] = n*n+1;
    for (int i = 0; i < count; ++i) {
        const struct row *v = &pool[i];
        bool supported = false;
        for (int j = 0; j < count && !supported; ++j)
            supported = pairing(&q, v, &pool[j], 0, 0, 0, 0, 0, 0);
        if (!supported)
            continue;
        ++compatible;
        int sums[ODD+1] = {0}, total = 0;
        for (int j = 0; j < q.k; ++j) {
            total += v->s[j];
            sums[q.size[j]] += v->s[j]*v->s[j];
        }
        sums[0] = total*total;
        for (int j = 0; j <= n; ++j) {
            if (sums[j] < low[j]) low[j] = sums[j];
            if (sums[j] > high[j]) high[j] = sums[j];
        }
    }
    bool ok = compatible > 0;
    for (int j = 0; j <= n; ++j)
        if (n*low[j] > goal[j] || n*high[j] < goal[j])
            ok = false;
    printf("%d %s %d %d %c\n", n, parts, count, compatible, ok ? 'Y' : 'X');
}

/* Independent checks on the high even survivors, conditional on coverage
   of both Gram matrices by the finite list. Recover the cut by direct
   elimination, then derive the two support contradictions from G. */
static const int evens[] = {22, 34, 58};
static mpz_t cut[3], seen[3][3];
static int cases[3];

static void initialize_dual(void) {
    for (int t = 0; t < 3; ++t) {
        int n = evens[t], m = n/2;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                int u = i % m, v = j % m;
                bool edge = (u == 0 || v == 0) && u+v <= 2;
                gram[i][j] = i == j ? n : i/m != j/m ? 0 : edge ? -2 : 2;
            }
        }
        eliminate(n);
        mpz_init_set(cut[t], minor[n]);
    }
}

/* A nonzero minor modulo 1009 certifies a rational rank lower bound. */
static int lower_rank(int n, int lambda) {
    enum { P = 1009 };
    int a[CAP][CAP], row = 0;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            a[i][j] = (P + gram[i][j] - (i == j ? lambda : 0)) % P;
    for (int j = 0; j < n; ++j) {
        int pivot = row;
        while (pivot < n && !a[pivot][j])
            ++pivot;
        if (pivot == n)
            continue;
        for (int l = j; l < n; ++l) {
            int v = a[pivot][l];
            a[pivot][l] = a[row][l];
            a[row][l] = v;
        }
        for (int i = row+1; i < n; ++i) {
            int x = a[i][j];
            for (int l = j; l < n; ++l)
                a[i][l] = (a[row][j]*a[i][l] - x*a[row][l]) % P;
        }
        ++row;
    }
    return row;
}

static bool edge_obstruction(int n) {
    bool used[CAP] = {0};
    int count = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i+1; j < n; ++j) {
            if (used[i] || used[j])
                continue;
            bool eigen = true;
            for (int l = 0; l < n; ++l)
                if (gram[l][i]-gram[l][j] != (n+2)*((l == i)-(l == j)))
                    eigen = false;
            if (eigen) {
                used[i] = used[j] = true;
                ++count;
            }
        }
    }
    /* Disjoint differences span the eigenspace by rank. Their images
       must fit 2(n+2) squared mass on 2*count entries of magnitude <=2. */
    return count && lower_rank(n, n+2) == n-count && 8*count < 2*(n+2);
}

static bool grouped_obstruction(int n) {
    int first[CAP], second[CAP], weight[CAP] = {0}, k = 0;
    for (int i = 0; i < n; ++i) {
        int j = 0;
        for (; j < k; ++j) {
            int l = 0;
            while (l < n && gram[i][l] - (n-2)*(i == l) ==
                           gram[first[j]][l] - (n-2)*(first[j] == l))
                ++l;
            if (l == n)
                break;
        }
        if (j == k)
            first[k++] = i;
        else
            second[j] = i;
        ++weight[j];
    }
    if (lower_rank(n, n-2) != k)
        return false;
    /* The image of G-(n-2)I is exactly the vectors constant on groups.
       Bit b in reachable[a] records disjoint positive and negative
       supports of weights a,b, each a union of whole groups. */
    uint64_t reachable[CAP+1] = {1};
    int used = 0;
    for (int j = 0; j < k; ++j) {
        for (int a = used; a >= 0; --a) {
            reachable[a+weight[j]] |= reachable[a];
            reachable[a] |= reachable[a] << weight[j];
        }
        used += weight[j];
    }
    for (int i = 0; i < k; ++i) {
        if (weight[i] != 1)
            continue;
        for (int j = 0; j < k; ++j) {
            if (weight[j] != 2)
                continue;
            int u = first[i], v = first[j], w = second[j];
            int support = (n + gram[v][w])/2;
            int sum = (gram[u][v] + gram[u][w])/2;
            if (abs(sum) > support || (support+sum) % 2)
                return true;
            if (!((reachable[(support+sum)/2] >> ((support-sum)/2)) & 1))
                return true;
        }
    }
    return false;
}

static void dual_check(int n) {
    int t = 0;
    while (t < 3 && n != evens[t])
        ++t;
    need(t < 3, "even order");
    if (mpz_cmp(minor[n], cut[t]) < 0)
        return;
    for (int j = 0; j < cases[t]; ++j)
        need(mpz_cmp(minor[n], seen[t][j]) != 0, "nonunique dual case");
    need(cases[t] < 3, "unexpected dual cases");
    mpz_init_set(seen[t][cases[t]++], minor[n]);
    need(edge_obstruction(n) || grouped_obstruction(n), "dual support");
}

static void finish_dual(void) {
    need(cases[0] == 2 && cases[1] == 3 && cases[2] == 0, "dual coverage");
    for (int t = 0; t < 3; ++t) {
        for (int j = 0; j < cases[t]; ++j)
            mpz_clear(seen[t][j]);
        mpz_clear(cut[t]);
    }
    puts("dual verified 5");
}

static void record(char *s, bool rows, bool dual) {
    int n = (int)number(field(&s, ' '), CAP);
    need(target(n) || n == 11 || n == 58, "Gram order");
    char *parts = field(&s, ' ');
    char *edits = field(&s, ' ');
    natural(field(&s, ' '));
    char *primes = field(&s, ' ');
    char *bad = field(&s, ' ');
    need(s && strlen(s) == 1, "status field");
    if (strcmp(bad, "-") == 0)
        bad = NULL;

    bool unedited = !strcmp(edits, "-");
    char sizes[2*CAP+1];
    need(strlen(parts) < sizeof sizes, "partition length");
    strcpy(sizes, parts);
    expand(n, parts, edits);
    eliminate(n);
    need(mpz_cmp(claimed, minor[n]) == 0, "Gram determinant");
    mpz_mul_2exp(scratch, minor[n], 1);
    unsigned long prev = 0;
    int negatives = 0;
    while (primes) {
        unsigned long p = number(field(&primes, ','), ULONG_MAX);
        need(p > prev && prime(p) && mpz_divisible_ui_p(scratch, p), "prime list");
        prev = p;
        do {
            mpz_divexact_ui(scratch, scratch, p);
        } while (mpz_divisible_ui_p(scratch, p));
        if (hasse(n, p) < 0) {
            need(bad && p == number(field(&bad, ','), ULONG_MAX), "missing bad place");
            ++negatives;
        }
    }
    need(mpz_cmp_ui(scratch, 1) == 0, "incomplete factorization");
    need(!bad && negatives % 2 == 0, "extra bad place or product formula");
    char status = !mpz_perfect_square_p(minor[n]) ? 'N'
                : !mpz_divisible_2exp_p(minor[n], 2*(n-1)) ? 'D'
                : negatives ? 'H' : 'P';
    need(*s == status, "sieve status");
    if (rows && unedited && n % 2 && status == 'P')
        parity(n, sizes);
    if (dual && !(n % 2) && status == 'P')
        dual_check(n);
}

int main(int argc, char **argv) {
    need(argc == 3 && (!strcmp(argv[1], "gram") || !strcmp(argv[1], "sign") ||
                       !strcmp(argv[1], "parity") || !strcmp(argv[1], "dual")),
         "usage: check gram|sign|parity|dual FILE");
    FILE *fp = !strcmp(argv[2], "-") ? stdin : fopen(argv[2], "rb");
    need(fp != NULL, "input file");
    bool signs = !strcmp(argv[1], "sign"), rows = !strcmp(argv[1], "parity");
    mpz_inits(tmp, scratch, claimed, NULL);
    for (int i = 0; i <= CAP; ++i) {
        mpz_init2(minor[i], BITS);
        for (int j = 0; j < i; ++j)
            mpz_init2(work[i-1][j], BITS);
    }
    bool dual = !strcmp(argv[1], "dual");
    if (dual)
        initialize_dual();
    while (read_line(fp)) {
        if (signs)
            witness(line);
        else
            record(line, rows, dual);
    }
    need(lineno > 1 && !fclose(fp), "empty file or I/O error");
    for (int i = 0; i <= CAP; ++i) {
        mpz_clear(minor[i]);
        for (int j = 0; j < i; ++j)
            mpz_clear(work[i-1][j]);
    }
    mpz_clears(tmp, scratch, claimed, NULL);
    if (dual)
        finish_dual();
    else if (!rows)
        printf("%s verified %zu\n", argv[1], lineno-1);
    return EXIT_SUCCESS;
}
