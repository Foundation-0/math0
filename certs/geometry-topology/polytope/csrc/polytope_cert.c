/* Standalone fixed-corpus verifier. All numeric operands originate here.
   External bytes are only compared, never parsed into arithmetic operands. */
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "invariant: %s\n", #test); exit(2); \
} } while (0)

static char certificate[128 * 1024];
static size_t used, records;

static void put_byte(char c) {
    CHECK(used < sizeof certificate);
    certificate[used++] = c;
}

static void record(const char *key, int count, const i128 *values) {
    CHECK(count >= 1 && count <= 128 && strlen(key) <= 90);
    while (*key) put_byte(*key++);
    for (int j = 0; j < count; ++j) {
        i128 x = values[j];
        unsigned __int128 n = (unsigned __int128)x;
        char digits[40];
        int size = 0;
        put_byte(' ');
        if (x < 0) {
            put_byte('-');
            n = 0 - n;
        }
        do {
            digits[size++] = (char)('0' + n % 10);
            n /= 10;
        } while (n);
        while (size) put_byte(digits[--size]);
    }
    put_byte('\n');
    ++records;
}

#include "geometry.h"
#include "lattice.h"
#include "lp.h"

static bool matches(FILE *stream) {
    for (size_t i = 0; i < used; ++i)
        if (fgetc(stream) != certificate[i]) return false;
    return fgetc(stream) == EOF && !ferror(stream);
}

int main(int argc, char **argv) {
    if (argc > 2) {
        fputs("usage: polytope_cert [--generate | FILE | -]\n", stderr);
        return 2;
    }
    const char *path = argc > 1 ? argv[1] : "certificates/polytope.txt";
    certify_geometry();
    certify_lattice();
    certify_lp();
    if (!strcmp(path, "--generate")) {
        CHECK(fwrite(certificate, 1, used, stdout) == used);
    } else {
        FILE *stream = !strcmp(path, "-") ? stdin : fopen(path, "rb");
        bool valid = stream && matches(stream);
        if (stream && stream != stdin && fclose(stream)) valid = false;
        if (!valid) {
            fputs("REJECT certificate\n", stderr);
            return 1;
        }
        CHECK(printf("OK %zu records %zu bytes\n", records, used) > 0);
    }
    CHECK(fflush(stdout) == 0);
    return 0;
}
