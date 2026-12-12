#include "verify.h"

/* Shapes use zero padding. Indices, cell labels and local growth-rule
   increments are bounded by the maximum degree of a symmetric group here. */
enum { MAX_N = 8, MAX_PARTITIONS = 22, RSK_N = 6 };
typedef struct { int row[MAX_N]; } Shape;

static int same_shape(Shape a, Shape b)
{
    for (int r = 0; r < MAX_N; ++r)
        if (a.row[r] != b.row[r])
            return 0;
    return 1;
}

/* Cut a string of n cells into positive parts. The high bit marks the
   leftmost possible cut, so increasing masks give descending lexicographic
   order after discarding compositions with an ascent. */
static int shapes_for(int n, Shape *shapes)
{
    int count = 0;
    for (unsigned cuts = 0; cuts < (1u << (n - 1)); ++cuts) {
        Shape s = {0};
        int r = 0;
        for (int i = n - 1; i >= 0; --i) {
            ++s.row[r];
            if (i && (cuts & (1u << (i - 1))))
                ++r;
        }
        int valid = 1;
        for (int k = 1; k <= r; ++k)
            if (s.row[k] > s.row[k - 1])
                valid = 0;
        if (valid) {
            check(count < MAX_PARTITIONS, "too many partitions");
            shapes[count++] = s;
        }
    }
    return count;
}

static int height(Shape s)
{
    int h = 0;
    while (h < MAX_N && s.row[h])
        ++h;
    return h;
}

static wide hook_degree(Shape s, wide order)
{
    int column[MAX_N] = {0};
    for (int r = 0; r < MAX_N; ++r)
        for (int c = 0; c < s.row[r]; ++c)
            ++column[c];
    wide product = 1;
    for (int r = 0; r < MAX_N; ++r)
        for (int c = 0; c < s.row[r]; ++c) {
            int hook = s.row[r] - c + column[c] - r - 1;
            check(hook > 0, "empty hook");
            expect(hook);
            product = mul(product, hook);
        }
    return exact(order, product);
}

static wide class_size(Shape cycle, wide order)
{
    int copies[MAX_N + 1] = {0};
    wide centralizer = 1;
    for (int r = 0; r < MAX_N && cycle.row[r]; ++r) {
        int k = cycle.row[r];
        centralizer = mul(mul(centralizer, k), ++copies[k]);
    }
    return exact(order, centralizer);
}

/* In beta numbers, a length-k rim removal slides a bead k positions
   toward zero into a vacant slot. Its leg length counts crossed beads.
   Process the smallest remaining cycle first. */
static wide mn(unsigned beads, Shape cycles, int remaining)
{
    if (remaining == 0) {
        check(beads == (1u << MAX_N) - 1, "nonempty MN residue");
        return 1;
    }
    int k = cycles.row[remaining - 1];
    wide result = 0;
    for (int b = k; b < 2 * MAX_N; ++b) {
        unsigned from = 1u << b, to = from >> k;
        if (!(beads & from) || (beads & to))
            continue;
        int odd = 0;
        for (unsigned p = to << 1; p < from; p <<= 1)
            if (beads & p)
                odd = !odd;
        wide tail = mn(beads ^ from ^ to, cycles, remaining - 1);
        result = odd ? sub(result, tail) : add(result, tail);
    }
    return result;
}

static void characters(int n, wide order, int count, const Shape *shapes,
                       const wide *degree, const wide *size)
{
    wide chi[MAX_PARTITIONS][MAX_PARTITIONS];
    for (int i = 0; i < count; ++i) {
        unsigned beads = 0;
        for (int r = 0; r < MAX_N; ++r)
            beads |= 1u << (shapes[i].row[r] + MAX_N - 1 - r);
        begin("YCHAR");
        expect(n);
        expect(i);
        for (int j = 0; j < count; ++j) {
            chi[i][j] = mn(beads, shapes[j], height(shapes[j]));
            expect(chi[i][j]);
        }
        end();
        check(chi[i][count - 1] == degree[i], "MN identity column");
    }

    for (int i = 0; i < count; ++i)
        for (int j = 0; j < count; ++j) {
            wide row = 0, col = 0;
            wide weighted[MAX_PARTITIONS];
            for (int a = 0; a < count; ++a) {
                weighted[a] = mul(size[a], mul(chi[i][a], chi[j][a]));
                row = add(row, weighted[a]);
                col = add(col, mul(chi[a][i], chi[a][j]));
            }
            check(row == (i == j ? order : 0), "MN row orthogonality");
            check(col == (i == j ? exact(order, size[i]) : 0), "MN column orthogonality");
            begin("YKRON");
            expect(n);
            expect(i);
            expect(j);
            wide dimension = 0;
            for (int k = 0; k < count; ++k) {
                wide inner = 0;
                for (int a = 0; a < count; ++a)
                    inner = add(inner, mul(weighted[a], chi[k][a]));
                wide multiplicity = exact(inner, order);
                check(multiplicity >= 0, "negative Kronecker coefficient");
                expect(multiplicity);
                dimension = add(dimension, mul(degree[k], multiplicity));
            }
            end();
            check(dimension == mul(degree[i], degree[j]), "tensor dimension");
        }
}

/* A growth diagram entry [i][j] records the shape of the first i
   positions restricted to letters at most j. The two far edges encode
   the insertion and recording tableaux as saturated chains. */
typedef struct { Shape grid[RSK_N + 1][RSK_N + 1]; } Diagram;

static int maximum(int a, int b) { return a > b ? a : b; }
static int minimum(int a, int b) { return a < b ? a : b; }

static void grow(Diagram *d, const int *word)
{
    for (int i = 1; i <= RSK_N; ++i)
        for (int j = 1; j <= RSK_N; ++j) {
            int carry = word[i - 1] == j;
            for (int k = 0; k < MAX_N; ++k) {
                int north = d->grid[i - 1][j].row[k];
                int west = d->grid[i][j - 1].row[k];
                d->grid[i][j].row[k] = maximum(north, west) + carry;
                carry = minimum(north, west) - d->grid[i - 1][j - 1].row[k];
                check(carry == 0 || carry == 1, "invalid growth carry");
            }
            check(carry == 0, "RSK height exceeded");
        }
}

/* Read the witness itself, checking both the standard tableau conditions
   and equality of its entire boundary chain with the forward construction. */
static void read_edge(Diagram *d, const Diagram *forward, Shape s, int insertion)
{
    int seen[RSK_N + 1] = {0}, above[RSK_N] = {0};
    for (int r = 0; r < MAX_N; ++r) {
        int left = 0;
        for (int c = 0; c < s.row[r]; ++c) {
            wide value = number();
            check(value >= 1 && value <= RSK_N, "RSK label out of range");
            int x = (int)value;
            check(!seen[x] && x > left && x > above[c], "nonstandard tableau");
            seen[x] = 1;
            left = above[c] = x;
            for (int t = x; t <= RSK_N; ++t) {
                Shape *edge = insertion ? &d->grid[RSK_N][t] : &d->grid[t][RSK_N];
                ++edge->row[r];
            }
        }
    }
    for (int t = 1; t <= RSK_N; ++t) {
        int i = insertion ? RSK_N : t, j = insertion ? t : RSK_N;
        check(seen[t] && same_shape(d->grid[i][j], forward->grid[i][j]),
              "RSK boundary mismatch");
    }
}

static void undo_growth(Diagram *d, const int *word)
{
    for (int i = RSK_N; i >= 1; --i)
        for (int j = RSK_N; j >= 1; --j) {
            int carry = 0;
            for (int k = MAX_N - 1; k >= 0; --k) {
                int north = d->grid[i - 1][j].row[k];
                int west = d->grid[i][j - 1].row[k];
                d->grid[i - 1][j - 1].row[k] = minimum(north, west) - carry;
                carry = d->grid[i][j].row[k] - maximum(north, west);
                check(carry == 0 || carry == 1, "invalid inverse carry");
            }
            check(carry == (word[i - 1] == j), "inverse growth permutation");
        }
    const Shape empty = {0};
    for (int t = 0; t <= RSK_N; ++t)
        check(same_shape(d->grid[t][0], empty) && same_shape(d->grid[0][t], empty),
              "RSK origin");
}

static void unrank(int rank, int *word)
{
    int unused[RSK_N];
    for (int i = 0; i < RSK_N; ++i)
        unused[i] = i + 1;
    int block = 720;
    for (int t = 0; t < RSK_N; ++t) {
        block /= RSK_N - t;
        int at = rank / block;
        rank %= block;
        word[t] = unused[at];
        for (int i = at + 1; i < RSK_N - t; ++i)
            unused[i - 1] = unused[i];
    }
}

static void rsk(int count, const Shape *shapes, const wide *degree)
{
    int pairs[MAX_PARTITIONS] = {0}, diagonal[MAX_PARTITIONS] = {0};
    for (int rank = 0; rank < 720; ++rank) {
        int word[RSK_N];
        unrank(rank, word);
        Diagram forward = {0}, inverse = {0};
        grow(&forward, word);
        Shape s = forward.grid[RSK_N][RSK_N];
        int i = 0;
        while (i < count && !same_shape(s, shapes[i]))
            ++i;
        check(i < count, "unknown RSK shape");
        ++pairs[i];

        begin("YRSK");
        expect(rank);
        expect(i);
        int involution = 1;
        for (int t = 0; t < RSK_N; ++t) {
            expect(word[t]);
            if (word[word[t] - 1] != t + 1)
                involution = 0;
        }
        read_edge(&inverse, &forward, s, 1);
        /* Both chains end at the same corner. Start that shape afresh. */
        inverse.grid[RSK_N][RSK_N] = (Shape){0};
        read_edge(&inverse, &forward, s, 0);
        end();
        int equal = 1;
        for (int t = 1; t <= RSK_N; ++t)
            if (!same_shape(inverse.grid[t][RSK_N], inverse.grid[RSK_N][t]))
                equal = 0;
        check(equal == involution, "RSK diagonal mismatch");
        diagonal[i] += equal;
        undo_growth(&inverse, word);
    }
    for (int i = 0; i < count; ++i) {
        check(pairs[i] == mul(degree[i], degree[i]), "RSK pair count");
        check(diagonal[i] == degree[i], "RSK diagonal count");
    }
}

void young(void)
{
    wide order = 1, prev = 1, prev2 = 0;
    for (int n = 1; n <= MAX_N; ++n) {
        Shape shapes[MAX_PARTITIONS];
        wide degree[MAX_PARTITIONS], size[MAX_PARTITIONS];
        int count = shapes_for(n, shapes);
        order = mul(order, n);
        wide sum = 0, squares = 0, mass = 0, self_inverse = 0;
        for (int i = 0; i < count; ++i) {
            Shape s = shapes[i];
            begin("YHOOK");
            expect(n);
            expect(i);
            expect(height(s));
            for (int r = 0; r < height(s); ++r)
                expect(s.row[r]);
            degree[i] = hook_degree(s, order);
            size[i] = class_size(s, order);
            check(degree[i] > 0, "nonpositive degree");
            expect(degree[i]);
            expect(size[i]);
            end();
            sum = add(sum, degree[i]);
            squares = add(squares, mul(degree[i], degree[i]));
            mass = add(mass, size[i]);
            if (s.row[0] <= 2)
                self_inverse = add(self_inverse, size[i]);
        }
        check(mass == order && squares == order, "class mass or Plancherel");
        /* In an involution the last letter is fixed or has n-1 partners. */
        wide involutions = add(prev, mul(n - 1, prev2));
        check(sum == involutions && self_inverse == sum, "involution count");
        prev2 = prev;
        prev = involutions;
        begin("YSUM");
        expect(n);
        expect(count);
        expect(squares);
        expect(sum);
        end();
        characters(n, order, count, shapes, degree, size);
        if (n == RSK_N)
            rsk(count, shapes, degree);
    }
}
