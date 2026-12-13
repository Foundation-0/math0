/* Independent driver for exact comparisons, reduced results and overflow exits. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void check(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "reject: %s\n", message);
        exit(1);
    }
}

#include "../c/checked.h"
#include "../c/reader.h"

int main(void) {
    char line[512];
    while (fgets(line, sizeof line, stdin)) {
        char *end = strchr(line, '\n');
        check(end != NULL, "driver line too long");
        *end = 0;
        cursor = line;
        const char *op = label();
        Q a = q();
        Q b = q();
        Q r = num(0);
        if (!strcmp(op, "cmp")) {
            check(cmp(a, b) == integer(-1, 1), "comparison");
        } else {
            if (!strcmp(op, "add")) r = add(a, b);
            else if (!strcmp(op, "sub")) r = sub(a, b);
            else if (!strcmp(op, "mul")) r = mul(a, b);
            else if (!strcmp(op, "div")) r = divq(a, b);
            else check(0, "invalid operation");
            Q expected = q();
            check(r.n == expected.n && r.d == expected.d, "wrong reduced result");
        }
        check(*cursor == 0, "extra argument");
    }
    check(!ferror(stdin), "read failure");
    return 0;
}
