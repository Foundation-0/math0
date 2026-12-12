/* A standalone verifier. No generated tables, external libraries or file
   dependencies at run time. Compile this translation unit as C11. */
#include <setjmp.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
static int verifying, checking;
static jmp_buf rejected;

static void require(int ok, const char *msg) {
    if (!ok) {
        if (checking) longjmp(rejected, 1);
        fprintf(stderr, "REJECT %s\n", msg);
        exit(EXIT_FAILURE);
    }
}

static void write_fact(const char *s) {
    if (checking) return;
    if (verifying) {
        for (; *s; ++s) require(getchar() == *s, "catalogue mismatch");
    } else {
        require(fputs(s, stdout) >= 0, "cannot write output");
    }
}

static void start(const char *fmt, ...) {
    char key[128];
    va_list args;
    va_start(args, fmt);
    int size = vsnprintf(key, sizeof key, fmt, args);
    va_end(args);
    require(size > 0 && size < (int)sizeof key, "invalid key");
    write_fact(key);
}

static void num(long long x) {
    char text[32];
    int size = snprintf(text,sizeof text," %lld",x);
    require(size > 0 && size < (int)sizeof text, "invalid integer");
    write_fact(text);
}

static void end(void) { write_fact("\n"); }

#include "tutte.h"
#include "core.h"
#include "controls.h"
#include "rigidity.h"

enum { MAX_ROW = 131072 };

/* Parse one canonical signed decimal. Always consume the single leading
   space. The seven-digit bound keeps the parser inside signed int. */
static const char *cursor;

static int read_int(int lo, int hi) {
    require(*cursor == ' ', "missing space");
    ++cursor;
    int sign = 1, digits = 0, value = 0;
    if (*cursor == '-') { sign = -1; ++cursor; }
    while (*cursor >= '0' && *cursor <= '9') {
        require(++digits <= 7 && (digits == 1 || value), "invalid decimal");
        value = 10*value + (*cursor++ - '0');
    }
    require(digits && (sign == 1 || value), "invalid number");
    value *= sign;
    require(lo <= value && value <= hi, "out of range");
    return value;
}

/* A failed requirement in a batch rejects exactly one record. No resources
   are acquired after setjmp and the caller consumes the full line first. */
static int check_case(const char *row) {
    if (setjmp(rejected)) return 0;
    cursor = strchr(row, ' ');
    require(cursor != NULL, "short record");
    size_t len = (size_t)(cursor - row);
    require(len && len < 8, "invalid keyword");
    char kind[8] = {0};
    memcpy(kind, row, len);
    if (!strcmp(kind, "hinge")) {
        int coords[24];
        for (int i = 0; i < 24; ++i) coords[i] = read_int(-1,1);
        rig_check_hinge(coords);
    } else if (!strcmp(kind, "tu")) {
        cm_matrix a = {0};
        a.m = read_int(1,5);
        a.n = read_int(1,10);
        for (int i = 0; i < a.m*a.n; ++i) a.v[i] = read_int(-1,1);
        cm_tu("input", &a);
    } else {
        int n = read_int(0,14), size = 1<<n;
        int rank[CM_SETS];
        for (int i = 0; i < size; ++i) rank[i] = read_int(0,n);
        check_ranks(n,rank);
        if (!strcmp(kind,"matrix")) {
            require(1 <= n && n <= 10, "matrix width");
            int p = read_int(0,7);
            int h = read_int(1,5);
            int entries[50];
            for (int i = 0; i < h*n; ++i) entries[i] = read_int(-64,64);
            check_representation(n,rank,h,entries,p);
        } else if (!strcmp(kind,"minor")) {
            int c = read_int(0,size-1);
            int d = read_int(0,size-1);
            int sub[CM_SETS];
            int k = cm_minor(n,rank,c,d,sub);
            for (int s = 0; s < 1<<k; ++s)
                require(read_int(0,k) == sub[s], "minor mismatch");
        } else if (!strcmp(kind,"tutte")) {
            tp_poly p = tp_compute(rank,n);
            int terms = read_int(1,(n+1)*(n+1));
            for (int i = 0; i <= n; ++i)
                for (int j = 0; j <= n; ++j)
                    if (p.c[i][j]) {
                        require(read_int(0,n) == i && read_int(0,n) == j &&
                                read_int(1,size) == p.c[i][j], "wrong term");
                        --terms;
                    }
            require(terms == 0, "term count");
        } else {
            require(!strcmp(kind,"rank"), "invalid keyword");
        }
    }
    require(!*cursor, "trailing tokens");
    return 1;
}

static int check_stream(void) {
    static char row[MAX_ROW];
    int ch, failed = 0;
    checking = 1;
    while ((ch = getchar()) != EOF) {
        int valid = 1;
        size_t used = 0;
        do {
            if (ch == '\n') break;
            if (used >= MAX_ROW-1 || !ch) valid = 0;
            else row[used++] = (char)ch;
        } while ((ch = getchar()) != EOF);
        row[used] = 0;
        int ok = valid && ch == '\n' && check_case(row);
        failed |= !ok;
        puts(ok ? "ACCEPT" : "REJECT");
    }
    checking = 0;
    require(!ferror(stdin), "read error");
    return failed;
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1],"certify") &&
                     strcmp(argv[1],"verify") && strcmp(argv[1],"check"))) {
        fputs("usage: matroid_cert [certify|verify|check]\n",stderr);
        return 2;
    }
    int rc = 0;
    if (argc == 2 && !strcmp(argv[1],"check")) {
        rc = check_stream();
    } else {
        verifying = argc == 2 && !strcmp(argv[1],"verify");
        core_certify();
        rigidity_certify();
        tp_certify();
        if (verifying) {
            require(getchar() == EOF && !ferror(stdin), "trailing input");
            puts("ACCEPT");
        }
    }
    require(fflush(stdout) != EOF && !ferror(stdout), "write error");
    return rc;
}
