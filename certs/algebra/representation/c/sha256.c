/* SHA-256 word operations are defined modulo 2^32. */
#include "sha256.h"
#include <string.h>

static uint32_t rotate(uint32_t word, unsigned right)
{
    return (word >> right) | (word << (32 - right));
}

static void compress(Sha256 *hash)
{
    static const uint32_t constants[] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
        0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
        0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
        0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
        0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
        0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
        0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
    };
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        const unsigned char *p = hash->block + 4 * i;
        w[i] = ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16)
             | ((uint32_t)p[2] << 8) | p[3];
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t x = w[i-15], y = w[i-2];
        uint32_t s0 = rotate(x, 7) ^ rotate(x, 18) ^ (x >> 3);
        uint32_t s1 = rotate(y, 17) ^ rotate(y, 19) ^ (y >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t *v = hash->state;
    uint32_t a = v[0], b = v[1], c = v[2], d = v[3];
    uint32_t e = v[4], f = v[5], g = v[6], h = v[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t s1 = rotate(e, 6) ^ rotate(e, 11) ^ rotate(e, 25);
        uint32_t t = h + s1 + ((e & f) ^ (~e & g)) + constants[i] + w[i];
        uint32_t s0 = rotate(a, 2) ^ rotate(a, 13) ^ rotate(a, 22);
        uint32_t u = s0 + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t;
        d = c; c = b; b = a; a = t + u;
    }
    v[0] += a; v[1] += b; v[2] += c; v[3] += d;
    v[4] += e; v[5] += f; v[6] += g; v[7] += h;
}

void sha_init(Sha256 *hash)
{
    *hash = (Sha256){.state = {
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
    }};
}

void sha_update(Sha256 *hash, const unsigned char *data, size_t length)
{
    while (length) {
        size_t used = hash->bytes % 64;
        size_t take = 64 - used;
        if (take > length)
            take = length;
        memcpy(hash->block + used, data, take);
        data += take;
        hash->bytes += take;
        length -= take;
        if (used + take == 64)
            compress(hash);
    }
}

void sha_finish(Sha256 *hash, char hex[65])
{
    static const char digits[] = "0123456789abcdef";
    uint64_t bits = hash->bytes * 8;
    unsigned char pad[72] = {0x80};
    size_t count = 64 - hash->bytes % 64;
    if (count < 9)
        count += 64;
    for (unsigned i = 0; i < 8; ++i)
        pad[count - i - 1] = (unsigned char)(bits >> (8 * i));
    sha_update(hash, pad, count);
    for (int i = 0; i < 64; ++i)
        hex[i] = digits[(hash->state[i / 8] >> (28 - 4 * (i % 8))) & 15];
    hex[64] = '\0';
}
