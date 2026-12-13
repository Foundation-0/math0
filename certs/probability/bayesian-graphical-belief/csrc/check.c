/* Batch driver for the independent integer and rational differential tests. */
#include "bp.h"

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_NODES = 128, MAX_STATES = 128 };

struct node {
    size_t states, parent;
    int64_t local[MAX_STATES], table[MAX_STATES * MAX_STATES];
    int64_t msg[MAX_STATES];
    uint64_t arg[MAX_STATES], state;
};

static struct node tree[MAX_NODES + 1];

static void fail(const char *msg)
{
    fprintf(stderr, "native check failed: %s\n", msg);
    exit(EXIT_FAILURE);
}

static int64_t read_integer(int64_t low, int64_t high)
{
    char word[24], *end;
    size_t n = 0;
    int ch;
    do {
        ch = getchar();
    } while (isspace(ch));
    while (ch != EOF && !isspace(ch)) {
        if (n == sizeof word - 1 || ch == 0)
            fail("invalid integer token");
        word[n++] = (char)ch;
        ch = getchar();
    }
    word[n] = 0;
    errno = 0;
    intmax_t x = strtoimax(word, &end, 10);
    if (errno || word == end || *end || x < low || x > high)
        fail("invalid token");
    return (int64_t)x;
}

/* Children precede their unique parent. The dummy node n has a single
 * state, so the final message to n is the partition or optimum. */
static void run(size_t n, enum bp_op op, enum bp_isa isa)
{
    for (size_t i = 0; i < n; ++i) {
        struct node *v = tree + i;
        const int64_t *incoming[MAX_NODES];
        size_t count = 0, cols = tree[v->parent].states;
        for (size_t j = 0; j < i; ++j)
            if (tree[j].parent == i)
                incoming[count++] = tree[j].msg;
        struct bp_plan *plan = NULL;
        if (bp_open(&plan, op, isa, v->states, cols, v->table) != BP_OK)
            fail("could not prepare table");
        enum bp_status status = bp_step(plan, v->local, count, incoming, v->msg, v->arg);
        bp_close(plan);
        if (status != BP_OK)
            fail("invalid or out-of-range contraction");

        for (size_t j = 0; j < cols; ++j)
            printf(" %" PRId64, v->msg[j]);
        if (op != BP_SUM_PRODUCT)
            for (size_t j = 0; j < cols; ++j)
                printf(" %" PRIu64, v->arg[j]);
    }
    if (op != BP_SUM_PRODUCT) {
        tree[n].state = 0;
        for (size_t i = n; i-- > 0;) {
            struct node *v = tree + i;
            v->state = v->arg[tree[v->parent].state];
            if (v->state >= v->states)
                fail("invalid backpointer");
        }
        for (size_t i = 0; i < n; ++i)
            printf(" %" PRIu64, tree[i].state);
    }
    putchar('\n');
}

/* Invalid inputs should fail before changing the caller's outputs. */
static void boundaries(enum bp_isa isa)
{
    struct bp_plan *plan = NULL;
    int64_t out = -17;
    uint64_t arg = 19;
    const int64_t one[] = {1, 1}, neg[] = {-1, -1}, twice[] = {2, 2};
    const int64_t hi[] = {INT64_MAX, 1}, lo[] = {INT64_MIN, 0};
    const int64_t *incoming[] = {twice};
    if (bp_open(&plan, BP_SUM_PRODUCT, isa, SIZE_MAX, 2, one) != BP_OVERFLOW ||
        bp_open(&plan, BP_SUM_PRODUCT, isa, 0, 1, one) != BP_INVALID ||
        bp_open(&plan, BP_MAX_PRODUCT, isa, 1, 1, neg) != BP_INVALID ||
        bp_open(&plan, BP_SUM_PRODUCT, isa, 2, 1, one) != BP_OK)
        fail("dimension or sign check");
    if (bp_step(plan, hi, 0, NULL, &out, NULL) != BP_OVERFLOW ||
        bp_step(plan, hi, 1, incoming, &out, NULL) != BP_OVERFLOW ||
        bp_step(plan, neg, 0, NULL, &out, NULL) != BP_INVALID ||
        bp_step(plan, one, 1, NULL, &out, NULL) != BP_INVALID)
        fail("sum or incoming check");
    bp_close(plan);

    if (bp_open(&plan, BP_MAX_PRODUCT, isa, 2, 1, twice) != BP_OK ||
        bp_step(plan, hi, 0, NULL, &out, &arg) != BP_OVERFLOW ||
        bp_step(plan, one, 0, NULL, &out, NULL) != BP_INVALID)
        fail("multiplication or backpointer check");
    bp_close(plan);

    if (bp_open(&plan, BP_MAX_SUM, isa, 2, 1, neg) != BP_OK ||
        bp_step(plan, lo, 0, NULL, &out, &arg) != BP_OVERFLOW ||
        bp_step(plan, hi, 1, incoming, &out, &arg) != BP_OVERFLOW ||
        out != -17 || arg != 19)
        fail("signed range or output check");
    bp_close(plan);
}

int main(void)
{
    const char *names[] = {"auto", "scalar", "avx2", "avx512f"};
    for (int isa = BP_AUTO; isa <= BP_AVX512F; ++isa) {
        if (bp_available(isa)) {
            boundaries(isa);
            printf(" %s", names[isa]);
        } else {
            const int64_t one = 1;
            struct bp_plan *plan = NULL;
            if (bp_open(&plan, BP_SUM_PRODUCT, isa, 1, 1, &one) != BP_UNSUPPORTED)
                fail("unsupported ISA");
        }
    }
    putchar('\n');
    int64_t cases = read_integer(1, 100000);
    while (cases-- > 0) {
        enum bp_op op = (enum bp_op)read_integer(BP_SUM_PRODUCT, BP_MAX_SUM);
        size_t n = (size_t)read_integer(1, MAX_NODES);
        tree[n].states = 1;
        for (size_t i = 0; i < n; ++i)
            tree[i].states = (size_t)read_integer(1, MAX_STATES);
        for (size_t i = 0; i < n; ++i) {
            struct node *v = tree + i;
            v->parent = (size_t)read_integer((int64_t)i + 1, (int64_t)(i == n - 1 ? n : n - 1));
            for (size_t j = 0; j < v->states; ++j)
                v->local[j] = read_integer(INT64_MIN, INT64_MAX);
            for (size_t j = 0; j < v->states * tree[v->parent].states; ++j)
                v->table[j] = read_integer(INT64_MIN, INT64_MAX);
        }
        for (int isa = BP_AUTO; isa <= BP_AVX512F; ++isa)
            if (bp_available(isa))
                run(n, op, isa);
    }
    char extra;
    if (scanf(" %c", &extra) != EOF || ferror(stdin) || fflush(stdout) || ferror(stdout))
        fail("trailing token or I/O error");
    return EXIT_SUCCESS;
}
