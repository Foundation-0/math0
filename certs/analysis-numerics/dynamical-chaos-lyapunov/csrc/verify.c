/* Canonical, bounded ASCII reader for both individual proofs and full suites. */
#include "cert.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const struct {
    const char *name;
    unsigned rows;
    bool (*check)(const struct record *, unsigned);
} schema[KINDS] = {
    [LOGISTIC]   = {"logistic",   20, interval_check},
    [THRESHOLD]  = {"threshold",   3, interval_check},
    [TENT]       = {"tent",       14, interval_check},
    [DOUBLING]   = {"doubling",   20, interval_check},
    [CRITICAL]   = {"critical",    1, interval_check},
    [CHEBYSHEV]  = {"chebyshev",   5, interval_check},
    [FOLD]       = {"fold",        4, interval_check},
    [AREA]       = {"area",        1, torus_check},
    [SPLIT]      = {"split",       1, torus_check},
    [CAT]        = {"cat",        63, torus_check},
    [BAKER]      = {"baker",       6, torus_check},
    [COLLISION]  = {"collision",   1, torus_check},
    [COLLAPSE]   = {"collapse",    3, obstruction_check},
    [REORDER]    = {"reorder",     4, obstruction_check},
    [NONMINIMAL] = {"nonminimal",  2, obstruction_check}
};

static bool parse(char *line, struct record *r)
{
    char *p = strchr(line, ' ');
    if (!p)
        return false;
    *p = '\0';
    unsigned id = 0;
    while (id < KINDS && strcmp(schema[id].name, line))
        ++id;
    if (id == KINDS)
        return false;
    r->kind = (enum kind)id;
    r->count = 0;
    for (;;) {
        char *start = ++p;
        if (*p == '-')
            ++p;
        if (*p < '0' || *p > '9' || (*p == '0' && (p != start || (p[1] && p[1] != ' '))))
            return false;
        if (r->count == sizeof r->field / sizeof *r->field)
            return false;
        errno = 0;
        intmax_t n = strtoimax(start, &p, 10);
        if (errno == ERANGE || n < INT64_MIN || n > INT64_MAX)
            return false;
        r->field[r->count++] = (int64_t)n;
        if (!*p)
            return true;
        if (*p != ' ')
            return false;
    }
}

static bool verify(FILE *fp, bool single, unsigned *count)
{
    unsigned expected = 0, slot = 1;
    char line[512];
    size_t used = 0;
    int ch;
    while ((ch = fgetc(fp)) != EOF) {
        if (ch != '\n') {
            if (ch < 32 || ch > 126 || used >= sizeof line - 1)
                return false;
            line[used++] = (char)ch;
            continue;
        }
        line[used] = '\0';
        used = 0;
        struct record row;
        if (!parse(line, &row))
            return false;
        if (single ? *count != 0 : row.kind != expected)
            return false;
        if (!schema[row.kind].check(&row, single ? 0 : slot))
            return false;
        ++*count;
        if (!single && ++slot > schema[expected].rows) {
            ++expected;
            slot = 1;
        }
    }
    return !ferror(fp) && used == 0 && (single ? *count == 1 : expected == KINDS);
}

int main(int argc, char **argv)
{
    bool single = argc >= 2 && !strcmp(argv[1], "--row");
    if (argc != 2 + single) {
        fprintf(stderr, "usage: %s [--row] FILE|-\n", argv[0]);
        return 2;
    }
    const char *name = argv[1 + single];
    FILE *fp = !strcmp(name, "-") ? stdin : fopen(name, "rb");
    if (!fp) {
        perror(name);
        return 2;
    }
    unsigned rows = 0;
    bool ok = verify(fp, single, &rows);
    if (fp != stdin && fclose(fp))
        return 2;
    if (!ok) {
        fprintf(stderr, "rejected at record %u\n", rows + 1);
        return 1;
    }
    printf("verified %u record%s\n", rows, rows == 1 ? "" : "s");
    return 0;
}
