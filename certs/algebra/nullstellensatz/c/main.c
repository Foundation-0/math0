#include "core.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define INPUT_LIMIT (16u << 20)
#define RECORD_LIMIT 4096

static char input[INPUT_LIMIT + 1];
static char *cursor = input;
static int line;

void check(int condition, const char *message) {
    if (!condition) {
        fprintf(stderr, "invalid certificate at line %d: %s\n", line, message);
        exit(EXIT_FAILURE);
    }
}

/* FIPS 180-4 SHA-256. Arithmetic in the digest is modulo 2^32. */
static uint32_t rotr(uint32_t x, unsigned k) {
    return (x >> k) | (x << (32 - k));
}

static void compress(uint32_t h[8], const unsigned char *block) {
    static const uint32_t k[64] = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
    };
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (uint32_t)block[4*i] << 24 | (uint32_t)block[4*i+1] << 16
             | (uint32_t)block[4*i+2] << 8 | block[4*i+3];
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t x = w[i-15], y = w[i-2];
        uint32_t s = rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3);
        uint32_t t = rotr(y, 17) ^ rotr(y, 19) ^ (y >> 10);
        w[i] = w[i-16] + s + w[i-7] + t;
    }
    uint32_t a=h[0], b=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], j=h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t s = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
        uint32_t t = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
        uint32_t u = j + s + ((e & f) ^ (~e & g)) + k[i] + w[i];
        uint32_t v = t + ((a & b) ^ (b & c) ^ (a & c));
        j = g; g = f; f = e; e = d + u;
        d = c; c = b; b = a; a = u + v;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += j;
}

static void sha256(const unsigned char *data, size_t size, char digest[65]) {
    uint32_t h[8] = {
        0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
        0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19
    };
    uint64_t bits = (uint64_t)size * 8;
    while (size >= 64) {
        compress(h, data);
        data += 64;
        size -= 64;
    }
    unsigned char tail[128] = {0};
    memcpy(tail, data, size);
    tail[size] = 0x80;
    int padded = size < 56 ? 64 : 128;
    for (int i = 0; i < 8; ++i)
        tail[padded - i - 1] = (unsigned char)(bits >> (8 * i));
    compress(h, tail);
    if (padded == 128) compress(h, tail + 64);
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 64; ++i)
        digest[i] = hex[(h[i / 8] >> (28 - 4 * (i % 8))) & 15];
    digest[64] = '\0';
}

char **next(const char *tag, int count) {
    ++line;
    check(count >= 0 && count <= 4096, "invalid field count");
    char **fields = alloc((size_t)count * sizeof(char *));
    for (int i = -1; i < count; ++i) {
        char *start = cursor;
        while (*cursor && *cursor != ' ' && *cursor != '\n') ++cursor;
        check(cursor != start, "empty field or missing line");
        check(*cursor == (i + 1 == count ? '\n' : ' '), "incorrect field count");
        *cursor++ = '\0';
        if (i == -1) check(!strcmp(tag, start), "incorrect line tag");
        else fields[i] = start;
    }
    return fields;
}

static void identifier(const char *s) {
    size_t len = strlen(s);
    check(len > 0 && len <= 64, "invalid identifier length");
    for (; *s; ++s) {
        int valid = (*s >= 'A' && *s <= 'Z') || (*s >= 'a' && *s <= 'z')
                 || (*s >= '0' && *s <= '9') || *s == '-' || *s == '_';
        check(valid, "invalid identifier character");
    }
}

static int is_prime(int p) {
    if (p < 2) return 0;
    for (int d = 2; d*d <= p; ++d)
        if (!(p % d)) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fputs("usage: verify FILE\n", stderr);
        return EXIT_FAILURE;
    }
    FILE *fp = fopen(argv[1], "rb");
    check(fp != NULL, "could not open input");
    size_t size = fread(input, 1, sizeof(input), fp);
    check(!ferror(fp) && fclose(fp) == 0, "read failure");
    check(size > 0 && size <= INPUT_LIMIT && input[size - 1] == '\n', "size or missing final LF");
    for (size_t i = 0; i < size; ++i)
        check(input[i] == '\n' || (input[i] >= ' ' && input[i] <= '~'), "invalid input byte");
    char digest[65];
    sha256((unsigned char *)input, size, digest);
    next("CERT1", 0);
    const char *names[RECORD_LIMIT];
    int count = 0;
    while (*cursor) {
        char **args = next("@", 4);
        identifier(args[0]);
        identifier(args[1]);
        check(count < RECORD_LIMIT, "too many records");
        for (int i = 0; i < count; ++i)
            check(strcmp(names[i], args[1]) != 0, "duplicate record name");
        names[count++] = args[1];
        n = nat(args[2], MAXV);
        prime = nat(args[3], 65521);
        check(n > 0 && (!prime || is_prime(prime)), "invalid dimension or characteristic");
        verify_record(args[0], args[1]);
        next("end", 0);
        reset_arena();
    }
    check(count > 0, "empty corpus");
    printf("verified %d %s\n", count, digest);
    return EXIT_SUCCESS;
}
