/* Test the production arithmetic operations at both limits of the signed type. */
#include "verify.h"
#include "sha256.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void check(int condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "reject: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

int main(int argc, char **argv)
{
    check(argc == 2, "one operation required");
    const wide half = (wide)1 << 126;
    const wide lo = -half - half;
    const wide hi = half + (half - 1);
    const char *op = argv[1];
    if (!strcmp(op, "limits")) {
        check(add(hi, lo) == -1 && add(hi - 1, 1) == hi, "valid addition");
        check(sub(lo + 1, 1) == lo && sub(-1, lo) == hi, "valid subtraction");
        check(mul(-half, 2) == lo && mul(hi, 1) == hi, "valid multiplication");
        check(exact(lo, 1) == lo && exact(lo, -2) == half, "valid division");
        return 0;
    }
    if (!strcmp(op, "sha")) {
        /* Cross the padding boundary and a full block in small chunks. */
        unsigned char data[129];
        for (unsigned i = 0; i < sizeof data; ++i)
            data[i] = (unsigned char)i;
        for (unsigned n = 0; n <= sizeof data; ++n) {
            Sha256 h;
            char digest[65];
            sha_init(&h);
            for (unsigned i = 0; i < n; i += 7)
                sha_update(&h, data + i, n - i > 7 ? 7 : n - i);
            sha_finish(&h, digest);
            puts(digest);
        }
        return 0;
    }
    if (!strcmp(op, "add-high")) add(hi, 1);
    else if (!strcmp(op, "add-low")) add(lo, -1);
    else if (!strcmp(op, "sub-high")) sub(hi, -1);
    else if (!strcmp(op, "sub-low")) sub(lo, 1);
    else if (!strcmp(op, "mul-high")) mul(half, 2);
    else if (!strcmp(op, "mul-low")) mul(-half, 3);
    else if (!strcmp(op, "div-high")) exact(lo, -1);
    else if (!strcmp(op, "div-zero")) exact(hi, 0);
    else if (!strcmp(op, "remainder")) exact(-7, 2);
    check(0, "unexpected return");
    return EXIT_FAILURE;
}
