/* Exercise the standalone C algorithm on every DAG with increasing vertex IDs
   up to size five. Emit one answer per ordered query for the path oracle. */
#define main corpus_main
#include "../c/verify.c"
#undef main

int main(void)
{
    for (int n = 1; n <= 5; ++n) {
        unsigned limit = 1u << n;
        unsigned count = 1u << (n * (n - 1) / 2);
        for (unsigned code = 0; code < count; ++code) {
            /* Decode parent lists in lexicographic order, last varying fastest. */
            unsigned p[5], bits = code;
            for (int v = n - 1; v >= 0; --v) {
                p[v] = bits & ((1u << v) - 1u);
                bits >>= v;
            }
            for (unsigned x = 1; x < limit; x <<= 1) {
                for (unsigned y = 1; y < x; y <<= 1) {
                    for (unsigned z = 0; z < limit; ++z) {
                        if (z & (x | y)) continue;
                        putchar('0' + separated(n, p, x, y, z));
                        putchar('0' + separated(n, p, y, x, z));
                    }
                }
            }
        }
    }
    return ferror(stdout) != 0;
}
