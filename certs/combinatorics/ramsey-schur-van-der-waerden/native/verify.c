#include "test.h"

#include <errno.h>
#include <inttypes.h>
#include <string.h>

static uint64_t tested_bits;

static void compare(const Kernel *path, const char *kind, unsigned n,
                    const Batch *got, const Batch *want, unsigned rows)
{
    for (unsigned r = 0; r < rows; ++r) {
        for (unsigned l = 0; l < LANES; ++l) {
            uint64_t diff = got[r].bits[l] ^ want[r].bits[l];
            if (diff) {
                fprintf(stderr, "bit mismatch %s %s n=%u row=%u lane=%u xor=%016" PRIx64 "\n",
                        path->name, kind, n, r, l, diff);
                exit(2);
            }
        }
    }
    tested_bits += (uint64_t)rows * LANES * 64;
}

static int has(const Batch *row, unsigned l, unsigned i)
{
    return (row->bits[l] & bit(i)) != 0;
}

/* Enumerate the edges of every candidate. No neighbourhood intersections. */
static void check_graph(unsigned n, const Batch *adj, Cliques *want)
{
    memset(want, 0, sizeof(*want));
    unsigned p = 0, q = 0;
    for (unsigned i = 0; i + 2 < n; ++i) {
        for (unsigned j = i + 1; j + 1 < n; ++j) {
            for (unsigned k = j + 1; k < n; ++k) {
                for (unsigned l = 0; l < LANES; ++l) {
                    if (has(&adj[i], l, j) && has(&adj[i], l, k) && has(&adj[j], l, k)) {
                        want->tri[p].bits[l] |= bit(k);
                        for (unsigned t = k + 1; t < n; ++t) {
                            if (has(&adj[i], l, t) && has(&adj[j], l, t) && has(&adj[k], l, t))
                                want->quad[q].bits[l] |= bit(t);
                        }
                    }
                }
                if (k + 1 < n)
                    ++q;
            }
            ++p;
        }
    }

    Cliques got;
    for (unsigned a = 0; a < PATHS; ++a) {
        memset(&got, 0xff, sizeof(got));
        paths[a]->graph(n, adj, &got);
        compare(paths[a], "triangle", n, got.tri, want->tri, p);
        compare(paths[a], "clique", n, got.quad, want->quad, q);
    }
}

/* Enumerate actual integers. Every increasing pair is a possible AP prefix. */
static void check_set(unsigned n, const Batch *members, Patterns *want)
{
    memset(want, 0, sizeof(*want));
    for (unsigned l = 0; l < LANES; ++l) {
        for (unsigned x = 1; x <= n; ++x) {
            if (!has(members, l, x - 1))
                continue;
            for (unsigned y = x; y <= n; ++y) {
                if (!has(members, l, y - 1))
                    continue;
                if (x + y <= n && has(members, l, x + y - 1))
                    want->sum[x - 1].bits[l] |= bit(y - 1);
                unsigned d = y - x;
                if (d && y + d <= n && has(members, l, y + d - 1)) {
                    want->ap3[d - 1].bits[l] |= bit(x - 1);
                    if (y + 2 * d <= n && has(members, l, y + 2 * d - 1))
                        want->ap4[d - 1].bits[l] |= bit(x - 1);
                }
            }
        }
    }

    Patterns got;
    for (unsigned a = 0; a < PATHS; ++a) {
        memset(&got, 0xff, sizeof(got));
        paths[a]->set(n, members, &got);
        compare(paths[a], "3-AP", n, got.ap3, want->ap3, (n - 1) / 2);
        compare(paths[a], "4-AP", n, got.ap4, want->ap4, (n - 1) / 3);
        compare(paths[a], "Schur", n, got.sum, want->sum, n / 2);
    }
}

static uint64_t domain(unsigned n)
{
    return UINT64_MAX >> (64 - n);
}

static void graph_pair(unsigned n, Batch *adj, Cliques *red, Cliques *blue)
{
    check_graph(n, adj, red);
    for (unsigned i = 0; i < n; ++i)
        for (unsigned l = 0; l < LANES; ++l)
            adj[i].bits[l] ^= domain(n) ^ bit(i);
    check_graph(n, adj, blue);
}

static void set_pair(unsigned n, Batch *members)
{
    Patterns want;
    check_set(n, members, &want);
    for (unsigned l = 0; l < LANES; ++l)
        members->bits[l] ^= domain(n);
    check_set(n, members, &want);
}

static void exhaustive(void)
{
    Cliques red, blue;
    for (unsigned start = 0; start < (1u << 15); start += LANES) {
        Batch adj[6] = {0};
        unsigned edge = 0;
        for (unsigned i = 0; i < 6; ++i) {
            for (unsigned j = i + 1; j < 6; ++j) {
                for (unsigned l = 0; l < LANES; ++l) {
                    if ((start + l) & bit(edge)) {
                        adj[i].bits[l] |= bit(j);
                        adj[j].bits[l] |= bit(i);
                    }
                }
                ++edge;
            }
        }
        graph_pair(6, adj, &red, &blue);
    }

    for (unsigned n = 9; n <= 16; n += 7) {
        for (unsigned start = 0; start < (1u << n); start += LANES) {
            Batch members;
            for (unsigned l = 0; l < LANES; ++l)
                members.bits[l] = start + l;
            set_pair(n, &members);
        }
    }
}

static void stress(void)
{
    /* Include empty and complete colour classes at every size. */
    for (unsigned n = 1; n <= MAX_VERTICES; ++n) {
        Cliques red, blue;
        Batch adj[MAX_VERTICES] = {0};
        for (unsigned i = 0; i < 128; i += LANES) {
            if (i)
                random_graph(n, adj);
            graph_pair(n, adj, &red, &blue);
        }
    }
    for (unsigned n = 1; n <= MAX_VALUE; ++n) {
        for (unsigned i = 0; i < 128; i += LANES) {
            Batch members;
            for (unsigned l = 0; l < LANES; ++l)
                members.bits[l] = i ? sample() & domain(n) : 0;
            set_pair(n, &members);
        }
    }
}

static void require(int condition)
{
    if (!condition) {
        fputs("Invalid or inconsistent certificate fixture\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static uint64_t number(char **line)
{
    require(**line == ' ' && (*line)[1] >= '0' && (*line)[1] <= '9');
    errno = 0;
    uintmax_t x = strtoumax(*line + 1, line, 10);
    require(!errno && x <= UINT64_MAX);
    return (uint64_t)x;
}

static unsigned count(const Batch *masks, size_t rows)
{
    unsigned total = 0;
    for (size_t i = 0; i < rows; ++i)
        for (uint64_t v = masks[i].bits[0]; v; v &= v - 1)
            ++total;
    return total;
}

#define COUNT(a) count((a), sizeof(a) / sizeof(Batch))

static void graph_fixture(unsigned n, char **row)
{
    Batch adj[MAX_VERTICES] = {0};
    for (unsigned i = 0; i < n; ++i) {
        uint64_t mask = number(row);
        require(mask <= domain(n) && !(mask & bit(i)));
        for (unsigned j = 0; j < i; ++j)
            require(has(&adj[j], 0, i) == ((mask & bit(j)) != 0));
        adj[i].bits[0] = mask;
    }
    Cliques red, blue;
    graph_pair(n, adj, &red, &blue);
    require(COUNT(red.tri) == number(row));
    require(COUNT(blue.tri) == number(row));
    require(COUNT(red.quad) == number(row));
    require(COUNT(blue.quad) == number(row));
}

static void set_fixture(unsigned n, char **row)
{
    Batch members = {0};
    members.bits[0] = number(row);
    require(members.bits[0] <= domain(n));
    Patterns want;
    check_set(n, &members, &want);
    require(COUNT(want.ap3) == number(row));
    require(COUNT(want.ap4) == number(row));
    require(COUNT(want.sum) == number(row));
}

static void fixtures(void)
{
    unsigned graphs[MAX_VERTICES + 1] = {[5] = 2, [6] = 1, [8] = 1, [17] = 1};
    unsigned sets[MAX_VALUE + 1] = {[1] = 1, [4] = 4, [8] = 4, [13] = 3, [34] = 2, [40] = 4};
    unsigned ng = 0, ns = 0;
    char line[512];
    while (fgets(line, sizeof(line), stdin)) {
        char *row = line + 1;
        uint64_t n = number(&row);
        if (line[0] == 'G') {
            require(n && n <= MAX_VERTICES && graphs[n]);
            graph_fixture((unsigned)n, &row);
            --graphs[n];
            ++ng;
        } else {
            require(line[0] == 'A' && n && n <= MAX_VALUE && sets[n]);
            set_fixture((unsigned)n, &row);
            --sets[n];
            ++ns;
        }
        require(strcmp(row, "\n") == 0);
    }
    require(!ferror(stdin) && ng == 5 && ns == 18);
    printf("Certificate fixtures: %u graphs, %u sets\n", ng, ns);
}

int main(void)
{
    require_cpu();
    fixtures();
    exhaustive();
    stress();
    puts("Exhaustive K6=32768, sets n=9:512 n=16:65536, both colours");
    puts("Additional cases: 128 per order for graphs 1..17 and sets 1..64");
    printf("Scalar, AVX2 and AVX-512F against enumeration: 0 differing bits in %" PRIu64 "\n",
           tested_bits);
    return 0;
}
