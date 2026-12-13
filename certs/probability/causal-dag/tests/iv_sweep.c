/* Read arbitrary endpoint pairs or named instrumental inequality witnesses. */
#define main corpus_main
#include "../c/verify.c"
#undef main

int main(void)
{
    char line[1024];
    int endpoints = 0, rays = 0;
    for (int i = 0; i < 1225; ++i) {
        require(fgets(line, sizeof line, stdin) != NULL, "missing IV sweep record");
        char *end = strchr(line, '\n');
        require(end != NULL, "incomplete IV sweep record");
        *end = '\0';
        Reader r = {line};
        const char *name = take(&r);
        if (!strcmp(name, "bounds")) {
            Q b[8];
            for (int k = 0; k < 8; ++k) b[k] = rat(&r);
            Q lo = iv_bound(&r, b, true);
            Q hi = iv_bound(&r, b, false);
            require(qcmp(lo, hi) <= 0, "reversed IV interval");
            endpoints += 2;
        } else {
            require(!strncmp(name, "falsify-", 8), "expected IV falsification");
            verify_iv(name, &r);
            ++rays;
        }
        require(!r.next, "trailing IV sweep field");
    }
    require(fgetc(stdin) == EOF && !ferror(stdin), "trailing IV sweep data");
    require(endpoints == 1778 && rays == 336, "incomplete IV sweep");
    return EXIT_SUCCESS;
}
