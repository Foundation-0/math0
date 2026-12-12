#include <stdbool.h>
#include <stdint.h>
#include <limits.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>

static const char *current = "corpus";

static void require(bool ok, const char *why)
{
    if (!ok) {
        fprintf(stderr, "rejected - %s - %s\n", current, why);
        exit(EXIT_FAILURE);
    }
}

#include "exact.h"
#include "sha256.h"
#include "graphs.h"
#include "scm.h"
#include "twins.h"
#include "iv.h"

typedef void (*Check)(const char *, Reader *);

static void record(FILE *in, Sha256 *sha, const char *kind, const char *name, Check check)
{
    current = name;
    char line[8192];
    size_t n = 0;
    for (;;) {
        int ch = fgetc(in);
        require(ch != EOF && n < sizeof line, "missing or oversized line");
        sha_byte(sha, (uint8_t)ch);
        if (ch == '\n') break;
        require(ch >= 32 && ch <= 126, "nonprinting byte");
        line[n++] = (char)ch;
    }
    line[n] = '\0';
    Reader r = {line};
    require(!strcmp(take(&r), kind) && !strcmp(take(&r), name), "unexpected record");
    check(name, &r);
    require(r.next == NULL, "trailing field");
}

int main(int argc, char **argv)
{
    require(argc <= 2, "usage: verify [corpus]");
    FILE *in = fopen(argc == 2 ? argv[1] : "certs/corpus.txt", "rb");
    require(in != NULL, "open failed");
    Sha256 sha = sha_init();
    for (size_t i = 0; i < sizeof graph_cases / sizeof *graph_cases; ++i)
        record(in, &sha, "GRAPH", graph_cases[i].name, verify_graph);
    static const char *const models[] = {
        "chain", "fork", "collider", "descendant", "simpson", "mbias", "front", "napkin"
    };
    static const char *const twins[] = {"bow", "manski0", "manski1"};
    static const char *const instruments[] = {
        "partial", "positive", "point", "falsify-00", "falsify-01", "falsify-10", "falsify-11"
    };
    for (size_t i = 0; i < sizeof models / sizeof *models; ++i)
        record(in, &sha, "SCM", models[i], verify_scm);
    for (size_t i = 0; i < sizeof twins / sizeof *twins; ++i)
        record(in, &sha, "TWIN", twins[i], verify_twin);
    for (size_t i = 0; i < sizeof instruments / sizeof *instruments; ++i)
        record(in, &sha, "IV", instruments[i], verify_iv);
    current = "corpus";
    require(fgetc(in) == EOF && !ferror(in), "trailing bytes or read error");
    require(!fclose(in), "close failed");
    sha_print(&sha);
    return EXIT_SUCCESS;
}
