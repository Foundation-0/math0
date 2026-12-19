/* SHA-256, FIPS 180-4. All word operations are modulo 2^32 by design. */
typedef struct {
    uint32_t h[8];
    uint64_t bytes;
    uint8_t block[64];
} Hash;

static Hash hash_init(void) {
    return (Hash){{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}, 0, {0}};
}

static uint32_t rotr(uint32_t x, int k) {
    return (x >> k) | (x << (32-k));
}

static void compress(Hash *ctx) {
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
        uint8_t *p = ctx->block + 4*i;
        w[i] = (uint32_t)p[0]<<24 | (uint32_t)p[1]<<16 | (uint32_t)p[2]<<8 | p[3];
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t x = w[i-15], y = w[i-2];
        w[i] = w[i-16] + (rotr(x,7)^rotr(x,18)^(x>>3)) + w[i-7]
             + (rotr(y,17)^rotr(y,19)^(y>>10));
    }
    uint32_t a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t t = h + (rotr(e,6)^rotr(e,11)^rotr(e,25))
                     + ((e&f)^(~e&g)) + k[i] + w[i];
        uint32_t u = (rotr(a,2)^rotr(a,13)^rotr(a,22)) + ((a&b)^(a&c)^(b&c));
        h = g; g = f; f = e; e = d + t;
        d = c; c = b; b = a; a = t + u;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

static void hash_bytes(Hash *ctx, const char *src, size_t n) {
    check(n <= UINT64_MAX/8 - ctx->bytes);
    for (size_t i = 0; i < n; ++i) {
        ctx->block[ctx->bytes++ % 64] = (uint8_t)src[i];
        if (!(ctx->bytes % 64)) compress(ctx);
    }
}

static void hash_print(Hash *ctx) {
    uint64_t bits = ctx->bytes * 8;
    size_t n = ctx->bytes % 64;
    ctx->block[n++] = 0x80;
    if (n > 56) {
        memset(ctx->block + n, 0, 64-n);
        compress(ctx);
        n = 0;
    }
    memset(ctx->block + n, 0, 56-n);
    for (int i = 0; i < 8; ++i)
        ctx->block[63-i] = (uint8_t)(bits >> (8*i));
    compress(ctx);
    for (int i = 0; i < 8; ++i) printf("%08x", (unsigned)ctx->h[i]);
    putchar('\n');
}
