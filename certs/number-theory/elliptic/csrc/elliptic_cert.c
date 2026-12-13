/* Standalone C11 replay. Only the fixed arithmetic instances enter the
   computations. Supplied certificates are compared as bounded byte strings. */
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t i64;
typedef __int128 i128;
#define LENGTH(x) (sizeof(x)/sizeof((x)[0]))

static char record[65536];
static size_t used;

static void check(int ok, const char *why)
{
    if (!ok) {
        fprintf(stderr,"rejected: %s\n",why);
        exit(1);
    }
}

static void emit(const char *format, ...) __attribute__((format(printf,1,2)));

static void emit(const char *format, ...)
{
    va_list args;
    va_start(args,format);
    int n = vsnprintf(record+used, sizeof(record)-used, format, args);
    va_end(args);
    check(n > 0 && (size_t)n < sizeof(record)-used, "output length");
    used += (size_t)n;
}

#include "models.h"
#include "cm.h"
#include "finite.h"
#include "tate.h"
#include "mordell.h"
#include "descent.h"

static void compute(void)
{
    models_rows();
    cm_rows();
    finite_rows();
    tate_rows();
    mordell_rows();
    descent_rows();
}

static int matches(const char *path)
{
    unsigned char data[sizeof(record)];
    FILE *f = fopen(path,"rb");
    if (!f) return 0;
    size_t size = fread(data,1,used+1,f);
    int ok = !ferror(f) && feof(f) && size == used && !memcmp(data,record,used);
    return fclose(f) == 0 && ok;
}

int main(int argc, char **argv)
{
    compute();
    if (argc == 1) {
        return fwrite(record,1,used,stdout) != used || fflush(stdout);
    }
    int failed=0;
    for (int i=1; i<argc; ++i) {
        int ok=matches(argv[i]);
        puts(ok ? "verified" : "rejected");
        failed |= !ok;
    }
    return failed;
}
