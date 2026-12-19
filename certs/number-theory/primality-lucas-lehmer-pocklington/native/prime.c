#include "prime.h"

void prime64(enum backend b, size_t count, const uint64_t *n, uint64_t *out)
{
    static const uint64_t bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    enum { block = 256 };
    uint64_t moduli[block], base[block], pass[block];
    size_t index[block];

    /* Small primes need a direct test since a multiple of n fails a raw
       strong round. Compact the surviving lanes after each larger round. */
    while (count) {
        size_t size = count < block ? count : block;
        size_t live = 0;
        for (size_t i = 0; i < size; ++i) {
            uint64_t x = n[i];
            out[i] = 0;
            if (x <= 37) {
                for (size_t j = 0; j < sizeof bases / sizeof *bases; ++j)
                    out[i] |= (x == bases[j]);
            } else if (x & 1) {
                moduli[live] = x;
                index[live++] = i;
            }
        }
        for (size_t j = 0; live && j < sizeof bases / sizeof *bases; ++j) {
            for (size_t i = 0; i < live; ++i)
                base[i] = bases[j];
            mr64(b, live, moduli, base, pass);
            size_t next = 0;
            for (size_t i = 0; i < live; ++i) {
                if (pass[i]) {
                    moduli[next] = moduli[i];
                    index[next++] = index[i];
                }
            }
            live = next;
        }
        for (size_t i = 0; i < live; ++i)
            out[index[i]] = 1;
        count -= size;
        n += size;
        out += size;
    }
}
