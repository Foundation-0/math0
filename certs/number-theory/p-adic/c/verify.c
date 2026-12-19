/* Standalone stream verifier. No generated code or external libraries. */
#include "common.h"
#include "json.h"
#include "sha256.h"
#include "geometry.h"
#include "polygons.h"
#include "lifting.h"
#include "local.h"

static char buffers[2][MAX_BYTES+1];

static Node next_line(FILE *file, Hash *digest, char *line) {
    ++line_number;
    check(fgets(line, MAX_BYTES+1, file) != NULL);
    size_t n = strlen(line);
    check(n > 0 && line[n-1] == '\n');
    hash_bytes(digest, line, n);
    return parse_line(line);
}

static void verify_record(Node r, int tag) {
    check(val(r, 0) == tag);
    switch (tag / 10) {
        case 1: verify_geometry(r); break;
        case 2: verify_polygons(r); break;
        case 3: case 5: verify_lifting(r); break;
        case 4: verify_local(r); break;
        default: check(false);
    }
}

int main(int argc, char **argv) {
    if (argc > 2) {
        fputs("usage: verify [file]\n", stderr);
        return 2;
    }
    FILE *file = fopen(argc == 2 ? argv[1] : "data/certificates.jsonl", "rb");
    if (!file) {
        perror("open corpus");
        return 2;
    }
    Hash digest = hash_init();
    Node header = next_line(file, &digest, buffers[0]);
    check(len(header) == 3 && val(header, 0) == 1 && val(header, 1) == 1);
    Node groups = at(header, 2);
    int n = len(groups);
    check(n > 0 && n <= 99);
    int tags[99], previous = 0;
    I counts[99];
    for (int i = 0; i < n; ++i) {
        Node g = at(groups, i);
        check(len(g) == 2 && val(g, 0) > previous && val(g, 0) < 100 && val(g, 1) > 0);
        previous = tags[i] = (int)val(g, 0);
        counts[i] = val(g, 1);
    }
    for (int i = 0; i < n; ++i) {
        for (I j = 0; j < counts[i]; ++j) {
            char *line = buffers[j & 1];
            Node r = next_line(file, &digest, line);
            if (j) check(strcmp(buffers[1-(j & 1)], line) < 0);
            verify_record(r, tags[i]);
        }
    }
    check(fgetc(file) == EOF && !ferror(file));
    check(fclose(file) == 0);
    hash_print(&digest);
    return fflush(stdout) == 0 ? 0 : 2;
}
