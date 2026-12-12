/* Standalone verifier. A failed check terminates before any digest is printed. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t line_number = 1;

static void check(int condition, const char *message) {
    if (!condition) {
        fprintf(stderr, "reject: line %" PRIu64 ": %s\n", line_number, message);
        exit(1);
    }
}

#include "sha256.h"
#include "checked.h"
#include "reader.h"
#define IS(s) (strcmp(kind, (s)) == 0)
#include "games.h"
#include "coalitions.h"
#include "markets.h"

static void record(char *line, char previous[64]) {
    cursor = line;
    const char *kind = label();
    const char *name = label();
    check(strcmp(name, previous) > 0, "names must increase");
    strcpy(previous, name);
    if (IS("minimax") || IS("blotto") || IS("nash") || IS("all-nash") ||
        IS("dominance") || IS("ce") || IS("farkas") || IS("irrational"))
        games(kind);
    else if (IS("tu") || IS("arrow") || IS("iia") || IS("condorcet"))
        coalitions(kind);
    else if (IS("vcg") || IS("paybid") || IS("myerson") || IS("matching") || IS("roth"))
        markets(kind);
    else check(0, "unknown kind");
    check(!*cursor, "trailing field");
}

int main(int argc, char **argv) {
    check(argc == 2, "usage: verify FILE");
    FILE *source = fopen(argv[1], "rb");
    check(source != NULL, "cannot open corpus");
    Hash digest = {.h = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                         0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19}};
    char line[65536], previous[64] = "";
    size_t used = 0;
    int c;
    while ((c = fgetc(source)) != EOF) {
        check(digest.bytes < UINT64_MAX / 8, "corpus too long");
        hash_byte(&digest, (uint8_t)c);
        if (c == '\n') {
            line[used] = '\0';
            record(line, previous);
            ++line_number;
            used = 0;
        } else {
            check(c >= 32 && c <= 126 && used < sizeof line - 1, "invalid byte or line too long");
            line[used++] = (char)c;
        }
    }
    check(!ferror(source), "input read failed");
    check(fclose(source) == 0, "input close failed");
    check(used == 0 && line_number > 1, "missing LF or empty corpus");
    hash_final(&digest);
    return fflush(stdout) == EOF;
}
