/*
 * qldpc_exact_cert.c — Pure ISO C11 Zero-Float Exact qLDPC & Q[i] Coupler Certifier
 *
 * Strictly zero floating-point types/operations, zero <math.h>, zero dynamic
 * allocation (no malloc/calloc/free), zero compiler builtins (__builtin_*),
 * zero non-standard extensions (__int128). Compiles cleanly under:
 *   gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic
 *   gcc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
 *       -Wall -Wextra -Werror -pedantic
 */

#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* ========================================================================= */
/* 1. Portable ISO C11 Bit Operations & 256-Bit Bitsets                      */
/* ========================================================================= */

static int popcount64(uint64_t x) {
    x = x - ((x >> 1) & 0x5555555555555555ULL);
    x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
    x = (x + (x >> 4)) & 0x0f0f0f0f0f0f0f0fULL;
    return (int)((x * 0x0101010101010101ULL) >> 56);
}

static int ctz64(uint64_t x) {
    static const int debruijn[64] = {
         0,  1, 48,  2, 57, 49, 28,  3,
        61, 58, 50, 42, 38, 29, 17,  4,
        62, 55, 59, 36, 53, 51, 43, 22,
        45, 39, 33, 30, 24, 18, 12,  5,
        63, 47, 56, 27, 60, 41, 37, 16,
        54, 35, 52, 21, 44, 32, 23, 11,
        46, 26, 40, 15, 34, 20, 31, 10,
        25, 14, 19,  9, 13,  8,  7,  6
    };
    uint64_t lsb = x & (0ULL - x);
    return debruijn[(lsb * 0x03f79d71b4cb0a89ULL) >> 58];
}

typedef struct {
    uint64_t w[4]; /* up to 256 bits */
} Bits;

static void b_zero(Bits *a) {
    a->w[0] = 0ULL; a->w[1] = 0ULL; a->w[2] = 0ULL; a->w[3] = 0ULL;
}

static void b_set(Bits *a, int i) {
    a->w[i >> 6] |= (1ULL << (i & 63));
}

static void b_flip(Bits *a, int i) {
    a->w[i >> 6] ^= (1ULL << (i & 63));
}

static int b_get(const Bits *a, int i) {
    return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL);
}

static int b_is_zero(const Bits *a) {
    return (a->w[0] | a->w[1] | a->w[2] | a->w[3]) == 0ULL;
}

static void b_xor_into(Bits *dst, const Bits *src) {
    dst->w[0] ^= src->w[0];
    dst->w[1] ^= src->w[1];
    dst->w[2] ^= src->w[2];
    dst->w[3] ^= src->w[3];
}

static int b_wt(const Bits *a) {
    return popcount64(a->w[0]) + popcount64(a->w[1]) +
           popcount64(a->w[2]) + popcount64(a->w[3]);
}

static int b_and_parity(const Bits *a, const Bits *b) {
    uint64_t x = (a->w[0] & b->w[0]) ^ (a->w[1] & b->w[1]) ^
                 (a->w[2] & b->w[2]) ^ (a->w[3] & b->w[3]);
    return popcount64(x) & 1;
}

static int b_and_not_wt(const Bits *a, const Bits *ban) {
    return popcount64(a->w[0] & ~ban->w[0]) +
           popcount64(a->w[1] & ~ban->w[1]) +
           popcount64(a->w[2] & ~ban->w[2]) +
           popcount64(a->w[3] & ~ban->w[3]);
}

static int b_pop_lsb(Bits *a) {
    for (int k = 0; k < 4; ++k) {
        if (a->w[k] != 0ULL) {
            int bit = ctz64(a->w[k]);
            a->w[k] &= (a->w[k] - 1ULL);
            return (k << 6) + bit;
        }
    }
    return -1;
}

static void b_to_hex(const Bits *a, int nbits, char *out) {
    static const char hex[] = "0123456789abcdef";
    int nibbles = (nbits + 3) / 4;
    for (int k = 0; k < nibbles; ++k) {
        int bit_hi = (nibbles - 1 - k) * 4;
        int val = 0;
        for (int b = 0; b < 4; ++b) {
            int idx = bit_hi + b;
            if (idx < nbits && b_get(a, idx)) {
                val |= (1 << b);
            }
        }
        out[k] = hex[val];
    }
    out[nibbles] = '\0';
}

static int b_from_hex(const char *s, int nbits, Bits *out) {
    b_zero(out);
    int nibbles = (nbits + 3) / 4;
    int len = (int)strlen(s);
    if (len != nibbles) return 0;
    for (int k = 0; k < nibbles; ++k) {
        char ch = s[k];
        int val = -1;
        if (ch >= '0' && ch <= '9') val = ch - '0';
        else if (ch >= 'a' && ch <= 'f') val = 10 + (ch - 'a');
        else if (ch >= 'A' && ch <= 'F') val = 10 + (ch - 'A');
        else return 0;
        int bit_lo = (nibbles - 1 - k) * 4;
        for (int b = 0; b < 4; ++b) {
            if ((val >> b) & 1) {
                int idx = bit_lo + b;
                if (idx >= nbits) return 0;
                b_set(out, idx);
            }
        }
    }
    return 1;
}

typedef struct {
    uint64_t w[2]; /* up to 128 checks */
} Synd;

static void s_zero(Synd *s) { s->w[0] = 0ULL; s->w[1] = 0ULL; }
static void s_set(Synd *s, int i) { s->w[i >> 6] |= (1ULL << (i & 63)); }
static int s_is_zero(const Synd *s) { return (s->w[0] | s->w[1]) == 0ULL; }
static int s_eq(const Synd *a, const Synd *b) { return a->w[0] == b->w[0] && a->w[1] == b->w[1]; }
static Synd s_xor(Synd a, Synd b) {
    Synd r; r.w[0] = a.w[0] ^ b.w[0]; r.w[1] = a.w[1] ^ b.w[1]; return r;
}
static int s_wt(const Synd *s) { return popcount64(s->w[0]) + popcount64(s->w[1]); }

/* ========================================================================= */
/* 2. Exact Stack-Only 768-Bit Signed BigInt, Q, Q[i], and Integer IEEE-754  */
/* ========================================================================= */

#define BI_LIMBS 24

static int g_bi_overflow = 0;

typedef struct {
    int sign; /* 0 for zero, +1 for positive, -1 for negative */
    int len;  /* number of active limbs (0 iff sign == 0) */
    uint32_t d[BI_LIMBS];
} BigInt;

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0U) {
        a->len--;
    }
    if (a->len == 0) a->sign = 0;
}

static BigInt bi_zero(void) {
    BigInt r;
    r.sign = 0;
    r.len = 0;
    memset(r.d, 0, sizeof(r.d));
    return r;
}

static BigInt bi_from_i64(int64_t v) {
    BigInt r = bi_zero();
    if (v == 0) return r;
    uint64_t mag;
    if (v < 0) {
        r.sign = -1;
        mag = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        r.sign = 1;
        mag = (uint64_t)v;
    }
    r.d[0] = (uint32_t)(mag & 0xffffffffULL);
    r.d[1] = (uint32_t)(mag >> 32);
    r.len = (r.d[1] != 0U) ? 2 : 1;
    return r;
}

static BigInt bi_from_u64(uint64_t mag) {
    BigInt r = bi_zero();
    if (mag == 0ULL) return r;
    r.sign = 1;
    r.d[0] = (uint32_t)(mag & 0xffffffffULL);
    r.d[1] = (uint32_t)(mag >> 32);
    r.len = (r.d[1] != 0U) ? 2 : 1;
    return r;
}

static int bi_is_zero(const BigInt *a) { return a->sign == 0; }

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (int i = a->len - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static BigInt bi_neg(BigInt a) {
    a.sign = -a.sign;
    return a;
}

static BigInt bi_abs(BigInt a) {
    if (a.sign < 0) a.sign = 1;
    return a;
}

static BigInt bi_add_abs(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    int n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0ULL;
    for (int i = 0; i < n; ++i) {
        uint64_t av = (i < a->len) ? (uint64_t)a->d[i] : 0ULL;
        uint64_t bv = (i < b->len) ? (uint64_t)b->d[i] : 0ULL;
        uint64_t sum = av + bv + carry;
        r.d[i] = (uint32_t)(sum & 0xffffffffULL);
        carry = sum >> 32;
    }
    r.len = n;
    if (carry != 0ULL) {
        if (r.len >= BI_LIMBS) { g_bi_overflow = 1; return bi_zero(); }
        r.d[r.len++] = (uint32_t)carry;
    }
    r.sign = (r.len > 0) ? 1 : 0;
    return r;
}

/* Requires |a| >= |b| */
static BigInt bi_sub_abs(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    int64_t borrow = 0;
    for (int i = 0; i < a->len; ++i) {
        int64_t av = (int64_t)a->d[i];
        int64_t bv = (i < b->len) ? (int64_t)b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += ((int64_t)1 << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        r.d[i] = (uint32_t)diff;
    }
    r.len = a->len;
    r.sign = 1;
    bi_norm(&r);
    return r;
}

static BigInt bi_add(const BigInt *a, const BigInt *b) {
    if (a->sign == 0) return *b;
    if (b->sign == 0) return *a;
    if (a->sign == b->sign) {
        BigInt r = bi_add_abs(a, b);
        if (r.sign != 0) r.sign = a->sign;
        return r;
    }
    int c = bi_cmp_abs(a, b);
    if (c == 0) return bi_zero();
    if (c > 0) {
        BigInt r = bi_sub_abs(a, b);
        r.sign = a->sign;
        return r;
    } else {
        BigInt r = bi_sub_abs(b, a);
        r.sign = b->sign;
        return r;
    }
}

static BigInt bi_sub(const BigInt *a, const BigInt *b) {
    BigInt nb = bi_neg(*b);
    return bi_add(a, &nb);
}

static BigInt bi_mul(const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) return bi_zero();
    if (a->len + b->len > BI_LIMBS) { g_bi_overflow = 1; return bi_zero(); }
    BigInt r = bi_zero();
    for (int i = 0; i < a->len; ++i) {
        uint64_t carry = 0ULL;
        uint64_t ai = (uint64_t)a->d[i];
        for (int j = 0; j < b->len; ++j) {
            uint64_t cur = (uint64_t)r.d[i + j] + ai * (uint64_t)b->d[j] + carry;
            r.d[i + j] = (uint32_t)(cur & 0xffffffffULL);
            carry = cur >> 32;
        }
        int k = i + b->len;
        while (carry != 0ULL) {
            if (k >= BI_LIMBS) { g_bi_overflow = 1; return bi_zero(); }
            uint64_t cur = (uint64_t)r.d[k] + carry;
            r.d[k] = (uint32_t)(cur & 0xffffffffULL);
            carry = cur >> 32;
            k++;
        }
    }
    r.len = a->len + b->len;
    if (r.len > BI_LIMBS) r.len = BI_LIMBS;
    r.sign = a->sign * b->sign;
    bi_norm(&r);
    return r;
}

static int bi_bitlen(const BigInt *a) {
    if (a->len == 0) return 0;
    uint32_t top = a->d[a->len - 1];
    int b = 0;
    while (top != 0U) { top >>= 1; b++; }
    return (a->len - 1) * 32 + b;
}

static int bi_get_bit(const BigInt *a, int pos) {
    int limb = pos >> 5;
    if (limb >= a->len) return 0;
    return (int)((a->d[limb] >> (pos & 31)) & 1U);
}

static void bi_set_bit(BigInt *a, int pos) {
    int limb = pos >> 5;
    if (limb >= BI_LIMBS) { g_bi_overflow = 1; return; }
    a->d[limb] |= (1U << (pos & 31));
    if (limb + 1 > a->len) a->len = limb + 1;
    a->sign = 1;
}

static BigInt bi_shl(const BigInt *a, int shift) {
    if (a->sign == 0 || shift == 0) return *a;
    int word_shift = shift >> 5;
    int bit_shift = shift & 31;
    if (a->len + word_shift + (bit_shift ? 1 : 0) > BI_LIMBS) {
        g_bi_overflow = 1;
        return bi_zero();
    }
    BigInt r = bi_zero();
    uint64_t carry = 0ULL;
    for (int i = 0; i < a->len; ++i) {
        uint64_t v = ((uint64_t)a->d[i] << bit_shift) | carry;
        r.d[i + word_shift] = (uint32_t)(v & 0xffffffffULL);
        carry = v >> 32;
    }
    r.len = a->len + word_shift;
    if (carry != 0ULL) {
        if (r.len >= BI_LIMBS) { g_bi_overflow = 1; return bi_zero(); }
        r.d[r.len++] = (uint32_t)carry;
    }
    r.sign = a->sign;
    bi_norm(&r);
    return r;
}

static void bi_divmod_abs(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    BigInt q = bi_zero();
    BigInt r = bi_zero();
    if (b->sign == 0) { g_bi_overflow = 1; *q_out = q; *r_out = r; return; }
    int blen = bi_bitlen(a);
    for (int pos = blen - 1; pos >= 0; --pos) {
        /* r = (r << 1) | bit(a, pos) */
        if (r.sign != 0) {
            r = bi_shl(&r, 1);
        }
        if (bi_get_bit(a, pos)) {
            if (r.sign == 0) {
                r.sign = 1; r.len = 1; r.d[0] = 1U;
            } else {
                r.d[0] |= 1U;
            }
        }
        if (bi_cmp_abs(&r, b) >= 0) {
            r = bi_sub_abs(&r, b);
            bi_set_bit(&q, pos);
        }
    }
    bi_norm(&q);
    bi_norm(&r);
    *q_out = q;
    *r_out = r;
}

static BigInt bi_gcd(BigInt a, BigInt b) {
    a = bi_abs(a);
    b = bi_abs(b);
    while (!bi_is_zero(&b)) {
        BigInt q, r;
        bi_divmod_abs(&a, &b, &q, &r);
        a = b;
        b = r;
    }
    return a;
}

static void bi_to_dec(const BigInt *a, char *buf, int buf_sz) {
    if (a->sign == 0) {
        if (buf_sz >= 2) { buf[0] = '0'; buf[1] = '\0'; }
        return;
    }
    BigInt cur = bi_abs(*a);
    BigInt base = bi_from_u64(1000000000ULL);
    uint32_t chunks[40];
    int nchunks = 0;
    while (!bi_is_zero(&cur)) {
        BigInt q, r;
        bi_divmod_abs(&cur, &base, &q, &r);
        chunks[nchunks++] = (r.len > 0) ? r.d[0] : 0U;
        cur = q;
    }
    int pos = 0;
    if (a->sign < 0 && pos < buf_sz - 1) buf[pos++] = '-';
    pos += snprintf(buf + pos, (size_t)(buf_sz - pos), "%u", chunks[nchunks - 1]);
    for (int i = nchunks - 2; i >= 0; --i) {
        pos += snprintf(buf + pos, (size_t)(buf_sz - pos), "%09u", chunks[i]);
    }
}

typedef struct {
    BigInt num;
    BigInt den;
} Q;

static Q q_norm(BigInt num, BigInt den) {
    Q r;
    if (den.sign == 0) { g_bi_overflow = 1; r.num = bi_zero(); r.den = bi_from_i64(1); return r; }
    if (num.sign == 0) { r.num = bi_zero(); r.den = bi_from_i64(1); return r; }
    if (den.sign < 0) { num = bi_neg(num); den = bi_neg(den); }
    BigInt g = bi_gcd(num, den);
    if (g.len > 1 || g.d[0] > 1U) {
        BigInt qn, rn, qd, rd;
        bi_divmod_abs(&num, &g, &qn, &rn);
        bi_divmod_abs(&den, &g, &qd, &rd);
        qn.sign = num.sign;
        qd.sign = 1;
        r.num = qn;
        r.den = qd;
    } else {
        r.num = num;
        r.den = den;
    }
    return r;
}

static Q q_i64(int64_t n, int64_t d) {
    return q_norm(bi_from_i64(n), bi_from_i64(d));
}

static Q q_zero(void) { return q_i64(0, 1); }
static Q q_one(void) { return q_i64(1, 1); }
static Q q_neg(Q a) { a.num = bi_neg(a.num); return a; }

static Q q_add(Q a, Q b) {
    BigInt t1 = bi_mul(&a.num, &b.den);
    BigInt t2 = bi_mul(&b.num, &a.den);
    BigInt n = bi_add(&t1, &t2);
    BigInt d = bi_mul(&a.den, &b.den);
    return q_norm(n, d);
}

static Q q_sub(Q a, Q b) {
    return q_add(a, q_neg(b));
}

static Q q_mul(Q a, Q b) {
    BigInt n = bi_mul(&a.num, &b.num);
    BigInt d = bi_mul(&a.den, &b.den);
    return q_norm(n, d);
}

static Q q_div(Q a, Q b) {
    BigInt n = bi_mul(&a.num, &b.den);
    BigInt d = bi_mul(&a.den, &b.num);
    return q_norm(n, d);
}

static int q_is_zero(Q a) { return a.num.sign == 0; }
static int q_eq(Q a, Q b) {
    Q diff = q_sub(a, b);
    return q_is_zero(diff);
}

static void q_print(Q a) {
    char nb[300], db[300];
    bi_to_dec(&a.num, nb, (int)sizeof(nb));
    if (a.den.len == 1 && a.den.d[0] == 1U) {
        fputs(nb, stdout);
    } else {
        bi_to_dec(&a.den, db, (int)sizeof(db));
        printf("%s/%s", nb, db);
    }
}

typedef struct {
    Q re;
    Q im;
} Qi;

static Qi qi_make(Q re, Q im) { Qi r; r.re = re; r.im = im; return r; }
static Qi qi_zero(void) { return qi_make(q_zero(), q_zero()); }
static Qi qi_one(void) { return qi_make(q_one(), q_zero()); }
static Qi qi_add(Qi a, Qi b) { return qi_make(q_add(a.re, b.re), q_add(a.im, b.im)); }
static Qi qi_sub(Qi a, Qi b) { return qi_make(q_sub(a.re, b.re), q_sub(a.im, b.im)); }
static Qi qi_neg(Qi a) { return qi_make(q_neg(a.re), q_neg(a.im)); }
static Qi qi_conj(Qi a) { return qi_make(a.re, q_neg(a.im)); }
static Qi qi_mul(Qi a, Qi b) {
    Q re = q_sub(q_mul(a.re, b.re), q_mul(a.im, b.im));
    Q im = q_add(q_mul(a.re, b.im), q_mul(a.im, b.re));
    return qi_make(re, im);
}
static Q qi_norm2(Qi a) { return q_add(q_mul(a.re, a.re), q_mul(a.im, a.im)); }
static Qi qi_inv(Qi a) {
    Q n2 = qi_norm2(a);
    return qi_make(q_div(a.re, n2), q_div(q_neg(a.im), n2));
}
static int qi_is_zero(Qi a) { return q_is_zero(a.re) && q_is_zero(a.im); }
static int qi_eq(Qi a, Qi b) { return q_eq(a.re, b.re) && q_eq(a.im, b.im); }

/* Exact pure-integer IEEE-754 binary64 round-to-nearest-even model (normal range). */
static uint64_t q_to_f64_bits(Q x) {
    if (x.num.sign == 0) return 0ULL;
    uint64_t sign = (x.num.sign < 0) ? 1ULL : 0ULL;
    BigInt num = bi_abs(x.num);
    BigInt den = x.den;
    int e = bi_bitlen(&num) - bi_bitlen(&den);
    if (e >= 0) {
        BigInt sd = bi_shl(&den, e);
        if (bi_cmp_abs(&num, &sd) < 0) e--;
    } else {
        BigInt sn = bi_shl(&num, -e);
        if (bi_cmp_abs(&sn, &den) < 0) e--;
    }
    int shift = 52 - e;
    BigInt snum, sden;
    if (shift >= 0) {
        snum = bi_shl(&num, shift);
        sden = den;
    } else {
        snum = num;
        sden = bi_shl(&den, -shift);
    }
    BigInt q, r;
    bi_divmod_abs(&snum, &sden, &q, &r);
    BigInt twice_r = bi_shl(&r, 1);
    int cmp = bi_cmp_abs(&twice_r, &sden);
    if (q.len > 2) g_bi_overflow = 1;
    uint64_t q64 = ((uint64_t)q.d[0]) | (((uint64_t)q.d[1]) << 32);
    if (cmp > 0 || (cmp == 0 && (q64 & 1ULL) == 1ULL)) {
        q64++;
    }
    if (q64 == (1ULL << 53)) {
        q64 >>= 1;
        e++;
    }
    uint64_t exp_bits = (uint64_t)(e + 1023);
    uint64_t mant_bits = q64 & ((1ULL << 52) - 1ULL);
    return (sign << 63) | (exp_bits << 52) | mant_bits;
}

static Q f64_bits_to_q(uint64_t bits) {
    uint64_t sign = (bits >> 63) & 1ULL;
    int exp = (int)((bits >> 52) & 0x7ffULL);
    uint64_t mant = bits & ((1ULL << 52) - 1ULL);
    if (exp == 0 && mant == 0ULL) return q_zero();
    uint64_t sig = (1ULL << 52) | mant;
    int e = exp - 1023 - 52;
    BigInt num = bi_from_u64(sig);
    BigInt den = bi_from_i64(1);
    if (e >= 0) num = bi_shl(&num, e);
    else den = bi_shl(&den, -e);
    if (sign) num = bi_neg(num);
    return q_norm(num, den);
}

static uint64_t f64_add(uint64_t a, uint64_t b) { return q_to_f64_bits(q_add(f64_bits_to_q(a), f64_bits_to_q(b))); }
static uint64_t f64_sub(uint64_t a, uint64_t b) { return q_to_f64_bits(q_sub(f64_bits_to_q(a), f64_bits_to_q(b))); }
static uint64_t f64_mul(uint64_t a, uint64_t b) { return q_to_f64_bits(q_mul(f64_bits_to_q(a), f64_bits_to_q(b))); }
static uint64_t f64_div(uint64_t a, uint64_t b) { return q_to_f64_bits(q_div(f64_bits_to_q(a), f64_bits_to_q(b))); }

/* ========================================================================= */
/* 3. Exact Finite Groups & 2BGA / CSS Code Construction                     */
/* ========================================================================= */

#define MAX_G 100
#define MAX_N 200
#define MAX_M 100

typedef struct {
    int L;
    int is_abelian;
    int mul[MAX_G][MAX_G];
    int inv[MAX_G];
} Group;

static void grp_finalize(Group *G) {
    G->is_abelian = 1;
    for (int a = 0; a < G->L; ++a) {
        G->inv[a] = -1;
        for (int b = 0; b < G->L; ++b) {
            if (G->mul[a][b] == 0) G->inv[a] = b;
            if (G->mul[a][b] != G->mul[b][a]) G->is_abelian = 0;
        }
    }
}

static void grp_cyclic(Group *G, int L) {
    G->L = L;
    for (int a = 0; a < L; ++a)
        for (int b = 0; b < L; ++b)
            G->mul[a][b] = (a + b) % L;
    grp_finalize(G);
}

static void grp_bb(Group *G, int ell, int m) {
    G->L = ell * m;
    for (int x1 = 0; x1 < ell; ++x1)
        for (int y1 = 0; y1 < m; ++y1)
            for (int x2 = 0; x2 < ell; ++x2)
                for (int y2 = 0; y2 < m; ++y2)
                    G->mul[x1 * m + y1][x2 * m + y2] =
                        ((x1 + x2) % ell) * m + ((y1 + y2) % m);
    grp_finalize(G);
}

static void grp_triv(Group *G, int a, int b, int c) {
    G->L = a * b * c;
    for (int i1 = 0; i1 < a; ++i1)
      for (int j1 = 0; j1 < b; ++j1)
        for (int k1 = 0; k1 < c; ++k1)
          for (int i2 = 0; i2 < a; ++i2)
            for (int j2 = 0; j2 < b; ++j2)
              for (int k2 = 0; k2 < c; ++k2) {
                  int u = (i1 * b + j1) * c + k1;
                  int v = (i2 * b + j2) * c + k2;
                  G->mul[u][v] = (((i1 + i2) % a) * b + ((j1 + j2) % b)) * c + ((k1 + k2) % c);
              }
    grp_finalize(G);
}

static void grp_semidirect(Group *G, int m, int ell, int c) {
    G->L = m * ell;
    int cpow[MAX_G];
    cpow[0] = 1 % m;
    for (int y = 1; y < ell; ++y) cpow[y] = (cpow[y - 1] * c) % m;
    for (int x1 = 0; x1 < m; ++x1)
      for (int y1 = 0; y1 < ell; ++y1)
        for (int x2 = 0; x2 < m; ++x2)
          for (int y2 = 0; y2 < ell; ++y2) {
              int xr = (x1 + cpow[y1] * x2) % m;
              int yr = (y1 + y2) % ell;
              G->mul[x1 * ell + y1][x2 * ell + y2] = xr * ell + yr;
          }
    grp_finalize(G);
}

static void grp_dihedral(Group *G, int m) {
    grp_semidirect(G, m, 2, m - 1);
}

static void grp_a4(Group *G) {
    /* Lexicographically ordered even permutations of {0,1,2,3}, (p*q)(i) = p(q(i)). */
    int perms[12][4];
    int cnt = 0;
    for (int a = 0; a < 4; ++a)
      for (int b = 0; b < 4; ++b) if (b != a)
        for (int c = 0; c < 4; ++c) if (c != a && c != b) {
            int d = 6 - a - b - c;
            int p[4] = {a, b, c, d};
            int invs = 0;
            for (int i = 0; i < 4; ++i)
                for (int j = i + 1; j < 4; ++j)
                    if (p[i] > p[j]) invs++;
            if ((invs & 1) == 0) {
                for (int i = 0; i < 4; ++i) perms[cnt][i] = p[i];
                cnt++;
            }
        }
    G->L = cnt;
    for (int i = 0; i < cnt; ++i) {
        for (int j = 0; j < cnt; ++j) {
            int comp[4];
            for (int t = 0; t < 4; ++t) comp[t] = perms[i][perms[j][t]];
            int idx = -1;
            for (int k = 0; k < cnt; ++k) {
                if (perms[k][0] == comp[0] && perms[k][1] == comp[1] &&
                    perms[k][2] == comp[2] && perms[k][3] == comp[3]) {
                    idx = k; break;
                }
            }
            G->mul[i][j] = idx;
        }
    }
    grp_finalize(G);
}

static void grp_direct(Group *G, const Group *A, const Group *B) {
    G->L = A->L * B->L;
    for (int a1 = 0; a1 < A->L; ++a1)
      for (int b1 = 0; b1 < B->L; ++b1)
        for (int a2 = 0; a2 < A->L; ++a2)
          for (int b2 = 0; b2 < B->L; ++b2)
              G->mul[a1 * B->L + b1][a2 * B->L + b2] =
                  A->mul[a1][a2] * B->L + B->mul[b1][b2];
    grp_finalize(G);
}

typedef struct {
    int n, mx, mz;
    int is_2bga;
    int is_abelian_2bga;
    int L;
    Bits hx[MAX_M];
    Bits hz[MAX_M];
    /* Automorphism orbits on {0..n-1} */
    int n_orbits;
    int orbit_id[MAX_N];
    int orbit_rep[MAX_N];
    /* Abelian inversion-swap map phi: X <-> Z */
    int phi[MAX_N];
} CSSCode;

static void build_steane_7_1_3(CSSCode *C) {
    static const int H[3][7] = {
        {1,0,1,0,1,0,1},
        {0,1,1,0,0,1,1},
        {0,0,0,1,1,1,1}
    };
    memset(C, 0, sizeof(*C));
    C->n = 7; C->mx = 3; C->mz = 3;
    for (int r = 0; r < 3; ++r) {
        b_zero(&C->hx[r]); b_zero(&C->hz[r]);
        for (int j = 0; j < 7; ++j) {
            if (H[r][j]) { b_set(&C->hx[r], j); b_set(&C->hz[r], j); }
        }
    }
    C->n_orbits = 7;
    for (int j = 0; j < 7; ++j) { C->orbit_id[j] = j; C->orbit_rep[j] = j; }
}

static void build_golay_23_1_7(CSSCode *C) {
    static const int gen[8] = {0, 2, 5, 8, 9, 10, 11, 12};
    memset(C, 0, sizeof(*C));
    C->n = 23; C->mx = 11; C->mz = 11;
    for (int r = 0; r < 11; ++r) {
        b_zero(&C->hx[r]); b_zero(&C->hz[r]);
        for (int t = 0; t < 8; ++t) {
            int col = (r + gen[t]) % 23;
            b_set(&C->hx[r], col);
            b_set(&C->hz[r], col);
        }
    }
    /* Cyclic shifts are exact automorphisms of the [23,12,7] Golay code: 1 orbit. */
    C->n_orbits = 1;
    C->orbit_rep[0] = 0;
    for (int j = 0; j < 23; ++j) C->orbit_id[j] = 0;
}

static int perm_preserves_code(const CSSCode *C, const int *perm) {
    for (int side = 0; side < 2; ++side) {
        int m = (side == 0) ? C->mx : C->mz;
        const Bits *H = (side == 0) ? C->hx : C->hz;
        for (int r = 0; r < m; ++r) {
            Bits mapped;
            b_zero(&mapped);
            for (int c = 0; c < C->n; ++c) {
                if (b_get(&H[r], c)) b_set(&mapped, perm[c]);
            }
            int found = 0;
            for (int r2 = 0; r2 < m; ++r2) {
                if (mapped.w[0] == H[r2].w[0] && mapped.w[1] == H[r2].w[1] &&
                    mapped.w[2] == H[r2].w[2] && mapped.w[3] == H[r2].w[3]) {
                    found = 1; break;
                }
            }
            if (!found) return 0;
        }
    }
    return 1;
}

static void build_2bga(CSSCode *C, const Group *G, const int *sa, int na, const int *sb, int nb, int *aut_verified) {
    memset(C, 0, sizeof(*C));
    int L = G->L;
    C->n = 2 * L;
    C->mx = L;
    C->mz = L;
    C->is_2bga = 1;
    C->is_abelian_2bga = G->is_abelian;
    C->L = L;
    for (int x = 0; x < L; ++x) {
        for (int i = 0; i < na; ++i) {
            int y = G->mul[G->inv[sa[i]]][x];
            b_flip(&C->hx[x], y);
            b_flip(&C->hz[y], L + x);
        }
        for (int j = 0; j < nb; ++j) {
            int y = G->mul[x][G->inv[sb[j]]];
            b_flip(&C->hx[x], L + y);
            b_flip(&C->hz[y], x);
        }
    }
    /* Compute set-stabilizers U = {u : u A u^{-1} = A}, V = {v : v^{-1} B v = B}. */
    int inA[MAX_G], inB[MAX_G];
    memset(inA, 0, sizeof(inA)); memset(inB, 0, sizeof(inB));
    for (int i = 0; i < na; ++i) inA[sa[i]] ^= 1;
    for (int j = 0; j < nb; ++j) inB[sb[j]] ^= 1;
    int U[MAX_G], nU = 0, V[MAX_G], nV = 0;
    for (int u = 0; u < L; ++u) {
        int ok = 1;
        for (int g = 0; g < L; ++g) {
            int conj = G->mul[G->mul[u][g]][G->inv[u]];
            if (inA[conj] != inA[g]) { ok = 0; break; }
        }
        if (ok) U[nU++] = u;
    }
    for (int v = 0; v < L; ++v) {
        int ok = 1;
        for (int g = 0; g < L; ++g) {
            int conj = G->mul[G->mul[G->inv[v]][g]][v];
            if (inB[conj] != inB[g]) { ok = 0; break; }
        }
        if (ok) V[nV++] = v;
    }
    /* Explicitly verify every generator u in U (left mul) and v in V (right mul) preserves H_X and H_Z! */
    int ok_all = 1;
    for (int ui = 0; ui < nU; ++ui) {
        int perm[MAX_N];
        for (int x = 0; x < L; ++x) {
            int img = G->mul[U[ui]][x];
            perm[x] = img;
            perm[L + x] = L + img;
        }
        if (!perm_preserves_code(C, perm)) ok_all = 0;
    }
    for (int vi = 0; vi < nV; ++vi) {
        int perm[MAX_N];
        for (int x = 0; x < L; ++x) {
            int img = G->mul[x][V[vi]];
            perm[x] = img;
            perm[L + x] = L + img;
        }
        if (!perm_preserves_code(C, perm)) ok_all = 0;
    }
    *aut_verified = ok_all;

    /* Connected components of {0..L-1} under U (left) and V (right) act identically on both blocks. */
    int g_orb[MAX_G];
    for (int x = 0; x < L; ++x) g_orb[x] = -1;
    int ng = 0;
    int q[MAX_G];
    for (int start = 0; start < L; ++start) {
        if (g_orb[start] >= 0) continue;
        int head = 0, tail = 0;
        g_orb[start] = ng;
        q[tail++] = start;
        while (head < tail) {
            int cur = q[head++];
            for (int ui = 0; ui < nU; ++ui) {
                int nxt = G->mul[U[ui]][cur];
                if (g_orb[nxt] < 0) { g_orb[nxt] = ng; q[tail++] = nxt; }
            }
            for (int vi = 0; vi < nV; ++vi) {
                int nxt = G->mul[cur][V[vi]];
                if (g_orb[nxt] < 0) { g_orb[nxt] = ng; q[tail++] = nxt; }
            }
        }
        ng++;
    }
    /* Block 0 orbits are 0..ng-1, Block 1 orbits are ng..2*ng-1. */
    C->n_orbits = 2 * ng;
    for (int o = 0; o < 2 * ng; ++o) C->orbit_rep[o] = -1;
    for (int x = 0; x < L; ++x) {
        int o0 = g_orb[x];
        int o1 = ng + g_orb[x];
        C->orbit_id[x] = o0;
        C->orbit_id[L + x] = o1;
        if (C->orbit_rep[o0] < 0) C->orbit_rep[o0] = x;
        if (C->orbit_rep[o1] < 0) C->orbit_rep[o1] = L + x;
    }
    if (G->is_abelian) {
        for (int x = 0; x < L; ++x) {
            C->phi[x] = L + G->inv[x];
            C->phi[L + x] = G->inv[x];
        }
    }
}

/* ========================================================================= */
/* 4. Exact F_2 Linear Algebra, CSS Orthogonality, Girth & Exact Distance    */
/* ========================================================================= */

static int css_check_orth(const CSSCode *C) {
    for (int i = 0; i < C->mx; ++i)
        for (int j = 0; j < C->mz; ++j)
            if (b_and_parity(&C->hx[i], &C->hz[j]) != 0) return 0;
    return 1;
}

typedef struct {
    int rank;
    int piv_col[MAX_M];
    Bits rows[MAX_M];
} RREF;

static void compute_rref(const Bits *H, int m, int n, RREF *out) {
    Bits mat[MAX_M];
    for (int i = 0; i < m; ++i) mat[i] = H[i];
    int r = 0;
    for (int c = 0; c < n && r < m; ++c) {
        int piv = -1;
        for (int i = r; i < m; ++i) {
            if (b_get(&mat[i], c)) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != r) { Bits tmp = mat[r]; mat[r] = mat[piv]; mat[piv] = tmp; }
        for (int i = 0; i < m; ++i) {
            if (i != r && b_get(&mat[i], c)) b_xor_into(&mat[i], &mat[r]);
        }
        out->piv_col[r] = c;
        r++;
    }
    out->rank = r;
    for (int i = 0; i < r; ++i) out->rows[i] = mat[i];
}

static int in_rowspace(const RREF *rr, Bits v) {
    for (int i = 0; i < rr->rank; ++i) {
        if (b_get(&v, rr->piv_col[i])) b_xor_into(&v, &rr->rows[i]);
    }
    return b_is_zero(&v);
}

static int check_logical_witness(const Bits *H_chk, int m_chk, const RREF *stab_rref, const Bits *v) {
    if (b_is_zero(v)) return 0;
    for (int r = 0; r < m_chk; ++r) {
        if (b_and_parity(&H_chk[r], v) != 0) return 0;
    }
    return !in_rowspace(stab_rref, *v);
}

static void matrix_weights(const Bits *H, int m, int n,
                           int *min_rw, int *max_rw, int *min_cw, int *max_cw) {
    int mn_r = n + 1, mx_r = 0;
    int col_w[MAX_N];
    memset(col_w, 0, sizeof(col_w));
    for (int r = 0; r < m; ++r) {
        int w = b_wt(&H[r]);
        if (w < mn_r) mn_r = w;
        if (w > mx_r) mx_r = w;
        for (int c = 0; c < n; ++c) if (b_get(&H[r], c)) col_w[c]++;
    }
    int mn_c = m + 1, mx_c = 0;
    for (int c = 0; c < n; ++c) {
        if (col_w[c] < mn_c) mn_c = col_w[c];
        if (col_w[c] > mx_c) mx_c = col_w[c];
    }
    *min_rw = mn_r; *max_rw = mx_r; *min_cw = mn_c; *max_cw = mx_c;
}

static int tanner_girth(const Bits *H, int m, int n) {
    /* Exact shortest cycle in bipartite Tanner graph: nodes 0..m-1 (checks), m..m+n-1 (bits). */
    int V = m + n;
    int adj[MAX_M + MAX_N][MAX_N];
    int deg[MAX_M + MAX_N];
    memset(deg, 0, sizeof(deg));
    for (int r = 0; r < m; ++r) {
        for (int c = 0; c < n; ++c) {
            if (b_get(&H[r], c)) {
                adj[r][deg[r]++] = m + c;
                adj[m + c][deg[m + c]++] = r;
            }
        }
    }
    int best = V + 1;
    int dist[MAX_M + MAX_N], par[MAX_M + MAX_N], q[MAX_M + MAX_N];
    for (int s = 0; s < m; ++s) {
        for (int i = 0; i < V; ++i) { dist[i] = -1; par[i] = -1; }
        int head = 0, tail = 0;
        dist[s] = 0;
        q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            if (2 * dist[u] + 1 >= best) break;
            for (int k = 0; k < deg[u]; ++k) {
                int v = adj[u][k];
                if (dist[v] < 0) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q[tail++] = v;
                } else if (par[u] != v) {
                    int cyc = dist[u] + dist[v] + 1;
                    if (cyc < best) best = cyc;
                }
            }
        }
        if (best == 4) return 4;
    }
    return (best > V) ? 0 : best;
}

/* Exact Deterministic Iterative-Deepening Orbit-Symmetry MRV Branch-and-Bound */
typedef struct {
    int n, m_chk;
    const Bits *H_chk;
    const RREF *stab_rref;
    Synd col_mask[MAX_N];
    int max_col_wt;
    uint64_t nodes;
    uint64_t node_limit;
    int hit_limit;
    int found;
    Bits witness;
} DistSolver;

static void dist_dfs(DistSolver *S, Bits v, int rem, Synd synd, Bits banned) {
    if (S->found || S->hit_limit) return;
    S->nodes++;
    if (S->nodes > S->node_limit) { S->hit_limit = 1; return; }

    if (s_is_zero(&synd)) {
        if (rem == 0) {
            if (!in_rowspace(S->stab_rref, v)) {
                S->found = 1;
                S->witness = v;
            }
        }
        /* For rem > 0 with synd == 0: by min_weight_logical_support_minimal,
         * v is a nonempty stabilizer subset; no minimum-weight logical can contain v. */
        return;
    }
    if (rem == 0) return;

    /* Exact lower bound: each remaining qubit flips at most max_col_wt checks. */
    if (s_wt(&synd) > rem * S->max_col_wt) return;

    /* MRV: pick unsatisfied check r with fewest unbanned qubits (tie-break: smallest r). */
    int best_r = -1;
    int best_cnt = S->n + 1;
    for (int k = 0; k < 2; ++k) {
        uint64_t mask = synd.w[k];
        while (mask != 0ULL) {
            int bit = ctz64(mask);
            mask &= (mask - 1ULL);
            int r = (k << 6) + bit;
            int cnt = b_and_not_wt(&S->H_chk[r], &banned);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_r = r;
                if (cnt == 1) break;
            }
        }
        if (best_cnt == 1) break;
    }

    Bits cands;
    for (int k = 0; k < 4; ++k) cands.w[k] = S->H_chk[best_r].w[k] & ~banned.w[k];

    if (rem == 1) {
        while (!b_is_zero(&cands)) {
            int c = b_pop_lsb(&cands);
            if (s_eq(&synd, &S->col_mask[c])) {
                Bits cand_v = v;
                b_set(&cand_v, c);
                if (!in_rowspace(S->stab_rref, cand_v)) {
                    S->found = 1;
                    S->witness = cand_v;
                    return;
                }
            }
        }
        return;
    }

    Bits local_ban = banned;
    while (!b_is_zero(&cands)) {
        int c = b_pop_lsb(&cands);
        b_set(&local_ban, c);
        Bits next_v = v;
        b_set(&next_v, c);
        dist_dfs(S, next_v, rem - 1, s_xor(synd, S->col_mask[c]), local_ban);
        if (S->found || S->hit_limit) return;
    }
}

typedef struct {
    int d_lb;
    int d_ub;
    int exact;
    uint64_t nodes;
    Bits witness;
    int has_witness;
} DistResult;

static DistResult run_exact_dist_side(const Bits *H_chk, int m_chk, const RREF *stab_rref,
                                      int n, int n_orbits, const int *orbit_id,
                                      const int *orbit_rep, int max_t, uint64_t node_limit) {
    DistSolver S;
    memset(&S, 0, sizeof(S));
    S.n = n;
    S.m_chk = m_chk;
    S.H_chk = H_chk;
    S.stab_rref = stab_rref;
    S.node_limit = node_limit;
    for (int c = 0; c < n; ++c) {
        s_zero(&S.col_mask[c]);
        int cw = 0;
        for (int r = 0; r < m_chk; ++r) {
            if (b_get(&H_chk[r], c)) { s_set(&S.col_mask[c], r); cw++; }
        }
        if (cw > S.max_col_wt) S.max_col_wt = cw;
    }

    DistResult res;
    memset(&res, 0, sizeof(res));
    res.d_lb = 1;
    res.d_ub = n + 1;

    for (int t = 1; t <= max_t; ++t) {
        Bits prev_orbits_ban;
        b_zero(&prev_orbits_ban);
        for (int oi = 0; oi < n_orbits; ++oi) {
            int rep = orbit_rep[oi];
            Bits v;
            b_zero(&v);
            b_set(&v, rep);
            Bits ban = prev_orbits_ban;
            b_set(&ban, rep);
            dist_dfs(&S, v, t - 1, S.col_mask[rep], ban);
            if (S.found) {
                res.d_lb = t;
                res.d_ub = t;
                res.exact = 1;
                res.nodes = S.nodes;
                res.witness = S.witness;
                res.has_witness = 1;
                return res;
            }
            if (S.hit_limit) {
                res.d_lb = t;
                res.exact = 0;
                res.nodes = S.nodes;
                return res;
            }
            /* Completed orbit oi: no weight-t logical intersects orbits <= oi. */
            for (int q = 0; q < n; ++q) {
                if (orbit_id[q] == oi) b_set(&prev_orbits_ban, q);
            }
        }
        res.d_lb = t + 1;
    }
    res.exact = 0;
    res.nodes = S.nodes;
    return res;
}

/* ========================================================================= */
/* 5. Code Catalog (9 Benchmarks + 6 Tier-1 + 14 Tier-2 Frontier Codes)      */
/* ========================================================================= */

typedef enum {
    FAM_STEANE,
    FAM_GOLAY,
    FAM_CYCLIC,
    FAM_BB,
    FAM_TRIV,
    FAM_SEMIDIRECT,
    FAM_DIHEDRAL,
    FAM_D12_X_Z3,
    FAM_A4_X_Z3
} FamilyKind;

typedef struct {
    const char *name;
    const char *group_desc;
    const char *section; /* "benchmark", "tier1", "tier2" */
    FamilyKind fam;
    int p1, p2, p3;
    int na, nb;
    int sa[4];
    int sb[4];
    /* Optional pre-found witness hex strings for Tier-2 standard mode (verified from scratch!) */
    const char *wit_x_hex;
    const char *wit_z_hex;
} CodeSpec;

static const CodeSpec g_codes[] = {
    /* --- 9 Reference Benchmarks (ALL EXACT_CERTIFIED) --- */
    {"Steane_7_1_3", "Steane_Hamming_7", "benchmark", FAM_STEANE, 7,0,0, 0,0, {0,0,0,0}, {0,0,0,0}, NULL, NULL},
    {"BB_18_4_4", "Z_3xZ_3", "benchmark", FAM_BB, 3,3,0, 3,3, {0,1,3,0}, {0,1,7,0}, NULL, NULL},
    {"Golay_23_1_7", "Golay_Cyclic_23", "benchmark", FAM_GOLAY, 23,0,0, 0,0, {0,0,0,0}, {0,0,0,0}, NULL, NULL},
    {"GB_24_2_6", "Z_12", "benchmark", FAM_CYCLIC, 12,0,0, 4,4, {0,1,2,4}, {0,1,2,6}, NULL, NULL},
    {"NA_F21_42_4_asym", "Z_7_rt2_Z_3", "benchmark", FAM_SEMIDIRECT, 7,3,2, 3,4, {0,13,18,0}, {0,9,13,19}, NULL, NULL},
    {"BB_72_12_6", "Z_6xZ_6", "benchmark", FAM_BB, 6,6,0, 3,3, {18,1,2,0}, {3,6,12,0}, NULL, NULL},
    {"BB_90_8_10", "Z_15xZ_3", "benchmark", FAM_BB, 15,3,0, 3,3, {27,1,2,0}, {0,6,21,0}, NULL, NULL},
    {"BB_108_8_10", "Z_9xZ_6", "benchmark", FAM_BB, 9,6,0, 3,3, {18,1,2,0}, {3,6,12,0}, NULL, NULL},
    {"IBM_Gross_144_12_12", "Z_12xZ_6", "benchmark", FAM_BB, 12,6,0, 3,3, {18,1,2,0}, {3,6,12,0}, NULL, NULL},

    /* --- 6 Tier-1 Fast Exact Discoveries (ALL g=6, EXACT_CERTIFIED in standard & deep) --- */
    {"BB_90_14_9_w8", "Z_15xZ_3", "tier1", FAM_BB, 15,3,0, 4,4, {0,13,23,24}, {0,27,33,28}, NULL, NULL},
    {"NA_A4xZ3_72_12_6_w6", "A_4xZ_3", "tier1", FAM_A4_X_Z3, 0,0,0, 3,3, {0,16,8,0}, {0,3,27,0}, NULL, NULL},
    {"NA_Z18rt7Z3_108_8_10_w6", "Z_18_rt7_Z_3", "tier1", FAM_SEMIDIRECT, 18,3,7, 3,3, {0,15,21,0}, {0,10,38,0}, NULL, NULL},
    {"GB_120_8_12_w6", "Z_60", "tier1", FAM_CYCLIC, 60,0,0, 3,3, {0,12,11,0}, {0,23,32,0}, NULL, NULL},
    {"Triv_144_12_12_w6", "Z_3xZ_4xZ_6", "tier1", FAM_TRIV, 3,4,6, 3,3, {0,39,57,0}, {0,5,22,0}, NULL, NULL},
    {"NA_Z15rt4Z6_180_12_12_w6", "Z_15_rt4_Z_6", "tier1", FAM_SEMIDIRECT, 15,6,4, 3,3, {0,28,80,0}, {0,23,25,0}, NULL, NULL},

    /* --- 14 Tier-2 Frontier Discoveries (ALL g=6; 13/14 EXACT_CERTIFIED in --deep, 1 UPPER_BOUND_WITNESS) --- */
    {"BB_192_18_14_w8", "Z_16xZ_6", "tier2", FAM_BB, 16,6,0, 4,4, {0,38,66,35}, {0,21,31,13},
     "322000010088000004000000000040000000000808082001",
     "020808080000000000040001000010000008804000022600"},
    {"BB_180_14_15_w8", "Z_15xZ_6", "tier2", FAM_BB, 15,6,0, 4,4, {0,76,81,1}, {0,39,58,10},
     "000001000000100000010002010044200044420004401",
     "110002110040210044020044000000400000001000000"},
    {"GB_168_16_13_w8", "Z_84", "tier2", FAM_CYCLIC, 84,0,0, 4,4, {0,25,77,34}, {0,28,2,38},
     "000000081000000804000010010401004050000005",
     "400000140401004100101000402000001020000000"},
    {"Triv_144_16_12_w8", "Z_3xZ_4xZ_6", "tier2", FAM_TRIV, 3,4,6, 4,4, {0,26,56,24}, {0,35,71,42},
     "000000540000000000000000000a8002a015",
     "a8000000000002a015000540000000000000"},
    {"GB_120_12_12_w8", "Z_60", "tier2", FAM_CYCLIC, 60,0,0, 4,4, {0,49,20,27}, {0,13,55,56},
     "201080000020000004080000063101",
     "0118c0000020401000080000021008"},
    {"BB_144_10_14_w8", "Z_12xZ_6", "tier2", FAM_BB, 12,6,0, 4,4, {0,63,34,42}, {0,47,58,71},
     "140000208003020002142000800000000081",
     "800000000080020441002021008200000460"},
    {"Triv_108_10_12_w8", "Z_3xZ_3xZ_6", "tier2", FAM_TRIV, 3,3,6, 4,4, {0,11,52,12}, {0,21,16,38},
     "000100085000000808003410101",
     "840102008404060011000400000"},
    {"GB_120_8_14_w8", "Z_60", "tier2", FAM_CYCLIC, 60,0,0, 4,4, {0,3,55,10}, {0,13,39,40},
     "042100000200000408404006182001",
     "000830c00404205000008000010840"},
    {"NA_Z15rt4Z6_180_12_14_w8", "Z_15_rt4_Z_6", "tier2", FAM_SEMIDIRECT, 15,6,4, 4,4, {0,65,29,40}, {0,8,24,68},
     "200040000a80100010200000400040000000040400101",
     "000020008200000088020008000000060001080000015"},
    {"NA_Z12rt5Z6_144_12_12_w8", "Z_12_rt5_Z_6", "tier2", FAM_SEMIDIRECT, 12,6,5, 4,4, {0,55,8,61}, {0,44,64,54},
     "000000000000000000000540015000540015",
     "000000000000000000000a80015000a80015"},
    {"NA_D12xZ3_144_12_12_w8", "D_12xZ_3", "tier2", FAM_D12_X_Z3, 0,0,0, 4,4, {0,30,14,26}, {0,65,66,17},
     "000000000000000000041041041041041041",
     "000000000000000000041041041041041041"},
    {"NA_Z12rt5Z4_96_8_11_w8", "Z_12_rt5_Z_4", "tier2", FAM_SEMIDIRECT, 12,4,5, 4,4, {0,19,36,46}, {0,14,7,11},
     "8200040208020000100001a1",
     "001110000840000100202043"},
    {"NA_Z27rt10Z3_162_8_14_w6", "Z_27_rt10_Z_3", "tier2", FAM_SEMIDIRECT, 27,3,10, 3,3, {0,4,17,0}, {0,11,28,0},
     "04020000000000200080011010800800080080809",
     "00040002000008202004000000000060110022011"},
    {"NA_Z15rt4Z6_180_12_15_16_w8", "Z_15_rt4_Z_6", "tier2", FAM_SEMIDIRECT, 15,6,4, 4,4, {0,67,43,18}, {0,68,64,20},
     "00000000000000000000000a20800a08a280088082008",
     "040451051010411400041400000000000000000000000"}
};

static int build_code_from_spec(const CodeSpec *sp, CSSCode *C, int *aut_ok) {
    Group G, A, B;
    *aut_ok = 1;
    switch (sp->fam) {
        case FAM_STEANE: build_steane_7_1_3(C); return 1;
        case FAM_GOLAY:  build_golay_23_1_7(C); return 1;
        case FAM_CYCLIC: grp_cyclic(&G, sp->p1); break;
        case FAM_BB:     grp_bb(&G, sp->p1, sp->p2); break;
        case FAM_TRIV:   grp_triv(&G, sp->p1, sp->p2, sp->p3); break;
        case FAM_SEMIDIRECT: grp_semidirect(&G, sp->p1, sp->p2, sp->p3); break;
        case FAM_DIHEDRAL: grp_dihedral(&G, sp->p1); break;
        case FAM_D12_X_Z3:
            grp_dihedral(&A, 12); grp_cyclic(&B, 3); grp_direct(&G, &A, &B); break;
        case FAM_A4_X_Z3:
            grp_a4(&A); grp_cyclic(&B, 3); grp_direct(&G, &A, &B); break;
        default:
            return 0;
    }
    build_2bga(C, &G, sp->sa, sp->na, sp->sb, sp->nb, aut_ok);
    return 1;
}

static void emit_code_json(const CodeSpec *sp, int deep_mode, int is_last) {
    CSSCode C;
    int aut_ok = 1;
    build_code_from_spec(sp, &C, &aut_ok);

    int orth_ok = css_check_orth(&C);
    RREF rx, rz;
    compute_rref(C.hx, C.mx, C.n, &rx);
    compute_rref(C.hz, C.mz, C.n, &rz);
    int k = C.n - rx.rank - rz.rank;

    int min_rwx, max_rwx, min_cwx, max_cwx;
    int min_rwz, max_rwz, min_cwz, max_cwz;
    matrix_weights(C.hx, C.mx, C.n, &min_rwx, &max_rwx, &min_cwx, &max_cwx);
    matrix_weights(C.hz, C.mz, C.n, &min_rwz, &max_rwz, &min_cwz, &max_cwz);

    int gx = tanner_girth(C.hx, C.mx, C.n);
    int gz = tanner_girth(C.hz, C.mz, C.n);
    int girth = (gx < gz) ? gx : gz;

    int is_tier2 = (strcmp(sp->section, "tier2") == 0);
    int max_t = (is_tier2 && !deep_mode) ? 8 : 16;
    uint64_t budget = deep_mode ? 150000000ULL : 10000000ULL;

    /* Exact X-distance search: ker(H_Z) \ row(H_X) */
    DistResult dx = run_exact_dist_side(C.hz, C.mz, &rx, C.n, C.n_orbits,
                                        C.orbit_id, C.orbit_rep, max_t, budget);
    DistResult dz;
    int abel_map_verified = 0;

    if (C.is_abelian_2bga) {
        /* For abelian 2BGA, inversion+swap phi maps H_X <-> H_Z identically (proved in Lean). */
        dz = dx;
        dz.nodes = 0ULL;
        if (dx.has_witness) {
            b_zero(&dz.witness);
            for (int c = 0; c < C.n; ++c) {
                if (b_get(&dx.witness, c)) b_set(&dz.witness, C.phi[c]);
            }
            dz.has_witness = 1;
            abel_map_verified = check_logical_witness(C.hx, C.mx, &rz, &dz.witness) &&
                                (b_wt(&dz.witness) == b_wt(&dx.witness));
        }
    } else if (sp->fam == FAM_STEANE || sp->fam == FAM_GOLAY) {
        /* Self-dual CSS (H_X == H_Z): independently run Z side as well. */
        dz = run_exact_dist_side(C.hx, C.mx, &rz, C.n, C.n_orbits,
                                 C.orbit_id, C.orbit_rep, max_t, budget);
    } else {
        /* Non-abelian 2BGA: MUST search BOTH X and Z independently (d_X != d_Z possible!). */
        dz = run_exact_dist_side(C.hx, C.mx, &rz, C.n, C.n_orbits,
                                 C.orbit_id, C.orbit_rep, max_t, budget);
    }

    /* If standard mode Tier-2 (or deep mode capped), verify embedded explicit witnesses from scratch! */
    if (!dx.has_witness && sp->wit_x_hex != NULL) {
        Bits wx;
        if (b_from_hex(sp->wit_x_hex, C.n, &wx) &&
            check_logical_witness(C.hz, C.mz, &rx, &wx)) {
            dx.witness = wx;
            dx.has_witness = 1;
            dx.d_ub = b_wt(&wx);
        }
    }
    if (!dz.has_witness && sp->wit_z_hex != NULL) {
        Bits wz;
        if (b_from_hex(sp->wit_z_hex, C.n, &wz) &&
            check_logical_witness(C.hx, C.mx, &rz, &wz)) {
            dz.witness = wz;
            dz.has_witness = 1;
            dz.d_ub = b_wt(&wz);
            if (C.is_abelian_2bga && dx.has_witness) {
                Bits mapped;
                b_zero(&mapped);
                for (int c = 0; c < C.n; ++c) {
                    if (b_get(&dx.witness, c)) b_set(&mapped, C.phi[c]);
                }
                int same = 1;
                for (int k = 0; k < 4; ++k) {
                    if (mapped.w[k] != dz.witness.w[k]) same = 0;
                }
                abel_map_verified = same && (dz.d_ub == dx.d_ub);
            }
        }
    }

    int wit_x_ok = dx.has_witness ? check_logical_witness(C.hz, C.mz, &rx, &dx.witness) : 0;
    int wit_z_ok = dz.has_witness ? check_logical_witness(C.hx, C.mx, &rz, &dz.witness) : 0;

    int d_lb = (dx.d_lb < dz.d_lb) ? dx.d_lb : dz.d_lb;
    int d_ub = (dx.d_ub < dz.d_ub) ? dx.d_ub : dz.d_ub;
    int both_exact = (dx.exact && dz.exact && dx.d_lb == dx.d_ub && dz.d_lb == dz.d_ub);
    if (!both_exact && dx.has_witness && dz.has_witness && d_lb == d_ub) {
        both_exact = 1;
    }

    char hex_x[64], hex_z[64];
    if (dx.has_witness) b_to_hex(&dx.witness, C.n, hex_x); else strcpy(hex_x, "");
    if (dz.has_witness) b_to_hex(&dz.witness, C.n, hex_z); else strcpy(hex_z, "");

    Q fom_lb = q_i64((int64_t)k * (int64_t)d_lb * (int64_t)d_lb, (int64_t)C.n);
    Q fom_ub = q_i64((int64_t)k * (int64_t)d_ub * (int64_t)d_ub, (int64_t)C.n);

    printf("    {\n");
    printf("      \"name\": \"%s\",\n", sp->name);
    printf("      \"group\": \"%s\",\n", sp->group_desc);
    printf("      \"is_abelian_2bga\": %s,\n", C.is_abelian_2bga ? "true" : "false");
    printf("      \"n\": %d,\n", C.n);
    printf("      \"k\": %d,\n", k);
    printf("      \"rank_x\": %d,\n", rx.rank);
    printf("      \"rank_z\": %d,\n", rz.rank);
    printf("      \"css_orthogonal\": %s,\n", orth_ok ? "true" : "false");
    printf("      \"aut_orbits_verified\": %s,\n", aut_ok ? "true" : "false");
    printf("      \"n_orbits\": %d,\n", C.n_orbits);
    printf("      \"row_wt_x\": [%d, %d],\n", min_rwx, max_rwx);
    printf("      \"row_wt_z\": [%d, %d],\n", min_rwz, max_rwz);
    printf("      \"col_wt_x\": [%d, %d],\n", min_cwx, max_cwx);
    printf("      \"col_wt_z\": [%d, %d],\n", min_cwz, max_cwz);
    printf("      \"girth_x\": %d,\n", gx);
    printf("      \"girth_z\": %d,\n", gz);
    printf("      \"girth\": %d,\n", girth);
    printf("      \"d_x_lb\": %d,\n", dx.d_lb);
    printf("      \"d_x_ub\": %d,\n", dx.has_witness ? dx.d_ub : -1);
    printf("      \"d_z_lb\": %d,\n", dz.d_lb);
    printf("      \"d_z_ub\": %d,\n", dz.has_witness ? dz.d_ub : -1);
    printf("      \"d_lb\": %d,\n", d_lb);
    printf("      \"d_ub\": %d,\n", (d_ub <= C.n) ? d_ub : -1);
    printf("      \"distance_status\": \"%s\",\n", both_exact ? "EXACT_CERTIFIED" : "UPPER_BOUND_WITNESS");
    printf("      \"fom_kd2_over_n_lb\": \""); q_print(fom_lb); printf("\",\n");
    printf("      \"fom_kd2_over_n_ub\": \"");
    if (d_ub <= C.n) q_print(fom_ub); else fputs("unbounded", stdout);
    printf("\",\n");
    printf("      \"nodes_x\": %llu,\n", (unsigned long long)dx.nodes);
    printf("      \"nodes_z\": %llu,\n", (unsigned long long)dz.nodes);
    printf("      \"witness_x_verified\": %s,\n", wit_x_ok ? "true" : "false");
    printf("      \"witness_z_verified\": %s,\n", wit_z_ok ? "true" : "false");
    printf("      \"abelian_duality_map_verified\": %s,\n", abel_map_verified ? "true" : "false");
    printf("      \"witness_x_hex\": \"%s\",\n", hex_x);
    printf("      \"witness_z_hex\": \"%s\"\n", hex_z);
    printf("    }%s\n", is_last ? "" : ",");
}

/* ========================================================================= */
/* 6. Exact Integer MacWilliams & Rains Farkas Impossibility Certifier       */
/* ========================================================================= */

static BigInt bi_binom(int n, int k) {
    if (k < 0 || k > n) return bi_zero();
    if (k == 0 || k == n) return bi_from_i64(1);
    if (k > n - k) k = n - k;
    BigInt res = bi_from_i64(1);
    for (int i = 1; i <= k; ++i) {
        BigInt mul = bi_from_i64((int64_t)(n - k + i));
        BigInt div = bi_from_i64((int64_t)i);
        BigInt q, r;
        res = bi_mul(&res, &mul);
        bi_divmod_abs(&res, &div, &q, &r);
        res = q;
    }
    return res;
}

static BigInt bi_pow_u32(uint32_t base, int exp) {
    BigInt res = bi_from_i64(1);
    BigInt b = bi_from_u64((uint64_t)base);
    for (int i = 0; i < exp; ++i) res = bi_mul(&res, &b);
    return res;
}

static BigInt bi_krawtchouk(int n, int j, int i, uint32_t q_minus_1) {
    BigInt acc = bi_zero();
    for (int r = 0; r <= j; ++r) {
        if (r > i || j - r > n - i) continue;
        BigInt c1 = bi_binom(i, r);
        BigInt c2 = bi_binom(n - i, j - r);
        BigInt pw = bi_pow_u32(q_minus_1, j - r);
        BigInt t1 = bi_mul(&c1, &c2);
        BigInt term = bi_mul(&t1, &pw);
        if (r & 1) term = bi_neg(term);
        acc = bi_add(&acc, &term);
    }
    return acc;
}

static void emit_farkas_section(void) {
    printf("  \"farkas_impossibility_certificates\": [\n");

    /* 1. Rains Quaternary [[5, 1, 4]] */
    {
        static const int64_t u[5] = {-220, -173, -53, 0, 0};
        static const int64_t v[6] = {220, 120, 0, 0, 56, 0};
        int n = 5, k = 1, d = 4;
        BigInt scale = bi_pow_u32(2, n - k); /* 16 */
        int dual_ok = 1;
        for (int j = d; j <= n; ++j) if (u[j - 1] < 0) dual_ok = 0;
        for (int j = 0; j <= n; ++j) if (v[j] < 0) dual_ok = 0;
        BigInt R0 = bi_zero(), maxR = bi_from_i64(-1000000000LL);
        int active_ok = 1;
        for (int i = 0; i <= n; ++i) {
            BigInt ri = bi_zero();
            for (int j = 1; j <= n; ++j) {
                BigInt kj = bi_krawtchouk(n, j, i, 3U);
                if (i == j) kj = bi_sub(&kj, &scale);
                BigInt uj = bi_from_i64(u[j - 1]);
                BigInt term = bi_mul(&uj, &kj);
                ri = bi_add(&ri, &term);
            }
            for (int j = 0; j <= n; ++j) {
                BigInt kj = bi_krawtchouk(n, j, i, 3U);
                if (i & 1) kj = bi_neg(kj);
                BigInt vj = bi_from_i64(v[j]);
                BigInt term = bi_mul(&vj, &kj);
                ri = bi_add(&ri, &term);
            }
            if (i == 0) R0 = ri;
            else {
                if (ri.sign > 0) active_ok = 0;
                if (i == 1 || bi_sub(&ri, &maxR).sign > 0) maxR = ri;
            }
        }
        char r0s[128], mrs[128];
        bi_to_dec(&R0, r0s, (int)sizeof(r0s));
        bi_to_dec(&maxR, mrs, (int)sizeof(mrs));
        int cert = (dual_ok && active_ok && R0.sign < 0);
        printf("    {\n");
        printf("      \"name\": \"Rains_Quaternary_5_1_4\",\n");
        printf("      \"model\": \"universal_quaternary_macwilliams_plus_rains_shadow\",\n");
        printf("      \"params\": [5, 1, 4],\n");
        printf("      \"dual_signs_ok\": %s,\n", dual_ok ? "true" : "false");
        printf("      \"all_active_residuals_nonpos\": %s,\n", active_ok ? "true" : "false");
        printf("      \"r0\": \"%s\",\n", r0s);
        printf("      \"max_active_residual\": \"%s\",\n", mrs);
        printf("      \"impossibility_certified\": %s\n", cert ? "true" : "false");
        printf("    },\n");
    }

    /* 2. Even-Weight Binary Self-Dual CSS [[7, 1, 4]] (matches Lean steane_7_1_4_impossible) */
    {
        static const int64_t u[7] = {-10, -5, -9, 10, 0, 0, 0};
        int n = 7, d = 4;
        BigInt scale = bi_from_i64(8); /* 2^{(7-1)/2} */
        int dual_ok = 1;
        for (int j = d; j <= n; ++j) if (u[j - 1] < 0) dual_ok = 0;
        BigInt R0 = bi_zero(), maxR = bi_zero();
        int active_ok = 1, first_act = 1;
        for (int i = 0; i <= n; i += 2) {
            BigInt ri = bi_zero();
            for (int j = 1; j <= n; ++j) {
                BigInt kj = bi_krawtchouk(n, j, i, 1U);
                if (i == j) kj = bi_sub(&kj, &scale);
                BigInt uj = bi_from_i64(u[j - 1]);
                BigInt term = bi_mul(&uj, &kj);
                ri = bi_add(&ri, &term);
            }
            if (i == 0) R0 = ri;
            else {
                if (ri.sign > 0) active_ok = 0;
                if (first_act || bi_sub(&ri, &maxR).sign > 0) { maxR = ri; first_act = 0; }
            }
        }
        char r0s[128], mrs[128];
        bi_to_dec(&R0, r0s, (int)sizeof(r0s));
        bi_to_dec(&maxR, mrs, (int)sizeof(mrs));
        int cert = (dual_ok && active_ok && R0.sign < 0);
        printf("    {\n");
        printf("      \"name\": \"EvenCSS_Binary_7_1_4\",\n");
        printf("      \"model\": \"even_weight_self_dual_binary_css_macwilliams\",\n");
        printf("      \"params\": [7, 1, 4],\n");
        printf("      \"dual_signs_ok\": %s,\n", dual_ok ? "true" : "false");
        printf("      \"all_active_residuals_nonpos\": %s,\n", active_ok ? "true" : "false");
        printf("      \"r0\": \"%s\",\n", r0s);
        printf("      \"max_active_residual\": \"%s\",\n", mrs);
        printf("      \"impossibility_certified\": %s\n", cert ? "true" : "false");
        printf("    },\n");
    }

    /* 3. Even-Weight Binary Self-Dual CSS [[23, 1, 8]] */
    {
        static const int64_t u[23] = {
            -47520, -47520, -18135, -17655, -4656, -656, -47520,
            651, 0, 0, 0, 0, 0, 0, 0, 47306, 0, 0, 1890, 0, 0, 47520, 0
        };
        int n = 23, d = 8;
        BigInt scale = bi_from_i64(2048); /* 2^{(23-1)/2} */
        int dual_ok = 1;
        for (int j = d; j <= n; ++j) if (u[j - 1] < 0) dual_ok = 0;
        BigInt R0 = bi_zero(), maxR = bi_zero();
        int active_ok = 1, first_act = 1;
        for (int i = 0; i <= n; i += 2) {
            BigInt ri = bi_zero();
            for (int j = 1; j <= n; ++j) {
                BigInt kj = bi_krawtchouk(n, j, i, 1U);
                if (i == j) kj = bi_sub(&kj, &scale);
                BigInt uj = bi_from_i64(u[j - 1]);
                BigInt term = bi_mul(&uj, &kj);
                ri = bi_add(&ri, &term);
            }
            if (i == 0) R0 = ri;
            else {
                if (ri.sign > 0) active_ok = 0;
                if (first_act || bi_sub(&ri, &maxR).sign > 0) { maxR = ri; first_act = 0; }
            }
        }
        char r0s[128], mrs[128];
        bi_to_dec(&R0, r0s, (int)sizeof(r0s));
        bi_to_dec(&maxR, mrs, (int)sizeof(mrs));
        int cert = (dual_ok && active_ok && R0.sign < 0);
        printf("    {\n");
        printf("      \"name\": \"EvenCSS_Binary_23_1_8\",\n");
        printf("      \"model\": \"even_weight_self_dual_binary_css_macwilliams\",\n");
        printf("      \"params\": [23, 1, 8],\n");
        printf("      \"dual_signs_ok\": %s,\n", dual_ok ? "true" : "false");
        printf("      \"all_active_residuals_nonpos\": %s,\n", active_ok ? "true" : "false");
        printf("      \"r0\": \"%s\",\n", r0s);
        printf("      \"max_active_residual\": \"%s\",\n", mrs);
        printf("      \"impossibility_certified\": %s\n", cert ? "true" : "false");
        printf("    }\n");
    }

    printf("  ],\n");
}

/* ========================================================================= */
/* 7. Deterministic Seeded Matched Random Null Control (xorshift64)          */
/* ========================================================================= */

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static void pick_distinct_shifts(uint64_t *rng, int L, int cnt, int *out) {
    out[0] = 0;
    for (int i = 1; i < cnt; ++i) {
        for (;;) {
            int cand = (int)(xorshift64(rng) % (uint64_t)L);
            int dup = 0;
            for (int j = 0; j < i; ++j) if (out[j] == cand) { dup = 1; break; }
            if (!dup) { out[i] = cand; break; }
        }
    }
}

static void emit_null_control_section(void) {
    uint64_t rng = 0x514c445043323032ULL;
    const int trials = 200;

    /* 1. Unstructured random sparse (6,6) pairs at n=144, mx=mz=72 */
    int unstruct_orth = 0;
    for (int tr = 0; tr < trials; ++tr) {
        CSSCode C;
        memset(&C, 0, sizeof(C));
        C.n = 144; C.mx = 72; C.mz = 72;
        for (int r = 0; r < 72; ++r) {
            int picked = 0;
            while (picked < 6) {
                int c = (int)(xorshift64(&rng) % 144ULL);
                if (!b_get(&C.hx[r], c)) { b_set(&C.hx[r], c); picked++; }
            }
            picked = 0;
            while (picked < 6) {
                int c = (int)(xorshift64(&rng) % 144ULL);
                if (!b_get(&C.hz[r], c)) { b_set(&C.hz[r], c); picked++; }
            }
        }
        if (css_check_orth(&C)) unstruct_orth++;
    }

    /* 2. Uniform cyclic GB Z_72 w=6 (n=144) */
    Group G72;
    grp_cyclic(&G72, 72);
    int cyc_orth = 0, cyc_kpos = 0, cyc_g6 = 0, cyc_k12_g6 = 0, cyc_max_k = 0, cyc_max_k_g6 = 0;
    for (int tr = 0; tr < trials; ++tr) {
        int sa[3], sb[3], aut_ok = 1;
        pick_distinct_shifts(&rng, 72, 3, sa);
        pick_distinct_shifts(&rng, 72, 3, sb);
        CSSCode C;
        build_2bga(&C, &G72, sa, 3, sb, 3, &aut_ok);
        if (css_check_orth(&C)) cyc_orth++;
        RREF rx, rz;
        compute_rref(C.hx, C.mx, C.n, &rx);
        compute_rref(C.hz, C.mz, C.n, &rz);
        int k = C.n - rx.rank - rz.rank;
        if (k > 0) cyc_kpos++;
        if (k > cyc_max_k) cyc_max_k = k;
        int gx = tanner_girth(C.hx, C.mx, C.n);
        int gz = tanner_girth(C.hz, C.mz, C.n);
        int g = (gx < gz) ? gx : gz;
        if (g >= 6) {
            cyc_g6++;
            if (k > cyc_max_k_g6) cyc_max_k_g6 = k;
            if (k >= 12) cyc_k12_g6++;
        }
    }

    /* 3. Uniform non-abelian Z_12 rt5 Z_6 w=8 (n=144) */
    Group Gna;
    grp_semidirect(&Gna, 12, 6, 5);
    int na_orth = 0, na_kpos = 0, na_g6 = 0, na_k12_g6 = 0, na_max_k = 0, na_max_k_g6 = 0;
    for (int tr = 0; tr < trials; ++tr) {
        int sa[4], sb[4], aut_ok = 1;
        pick_distinct_shifts(&rng, 72, 4, sa);
        pick_distinct_shifts(&rng, 72, 4, sb);
        CSSCode C;
        build_2bga(&C, &Gna, sa, 4, sb, 4, &aut_ok);
        if (css_check_orth(&C)) na_orth++;
        RREF rx, rz;
        compute_rref(C.hx, C.mx, C.n, &rx);
        compute_rref(C.hz, C.mz, C.n, &rz);
        int k = C.n - rx.rank - rz.rank;
        if (k > 0) na_kpos++;
        if (k > na_max_k) na_max_k = k;
        int gx = tanner_girth(C.hx, C.mx, C.n);
        int gz = tanner_girth(C.hz, C.mz, C.n);
        int g = (gx < gz) ? gx : gz;
        if (g >= 6) {
            na_g6++;
            if (k > na_max_k_g6) na_max_k_g6 = k;
            if (k >= 12) na_k12_g6++;
        }
    }

    printf("  \"matched_random_null_control\": {\n");
    printf("    \"seed_hex\": \"514c445043323032\",\n");
    printf("    \"trials_per_ensemble\": %d,\n", trials);
    printf("    \"unstructured_sparse_n144_w6\": {\n");
    printf("      \"css_orthogonal_count\": %d\n", unstruct_orth);
    printf("    },\n");
    printf("    \"uniform_cyclic_Z72_n144_w6\": {\n");
    printf("      \"css_orthogonal_count\": %d,\n", cyc_orth);
    printf("      \"k_positive_count\": %d,\n", cyc_kpos);
    printf("      \"girth_ge_6_count\": %d,\n", cyc_g6);
    printf("      \"k_ge_12_and_girth_ge_6_count\": %d,\n", cyc_k12_g6);
    printf("      \"max_k\": %d,\n", cyc_max_k);
    printf("      \"max_k_with_girth_ge_6\": %d\n", cyc_max_k_g6);
    printf("    },\n");
    printf("    \"uniform_nonabelian_Z12rt5Z6_n144_w8\": {\n");
    printf("      \"css_orthogonal_count\": %d,\n", na_orth);
    printf("      \"k_positive_count\": %d,\n", na_kpos);
    printf("      \"girth_ge_6_count\": %d,\n", na_g6);
    printf("      \"k_ge_12_and_girth_ge_6_count\": %d,\n", na_k12_g6);
    printf("      \"max_k\": %d,\n", na_max_k);
    printf("      \"max_k_with_girth_ge_6\": %d\n", na_max_k_g6);
    printf("    }\n");
    printf("  },\n");
}

/* ========================================================================= */
/* 8. Exact Q[i] Microwave Coupler Schur-Complement & Passivity Certifier    */
/* ========================================================================= */

typedef struct {
    Qi a[6][6];
} QiMat6;

static QiMat6 qimat_zero(void) {
    QiMat6 M;
    for (int i = 0; i < 6; ++i)
        for (int j = 0; j < 6; ++j) M.a[i][j] = qi_zero();
    return M;
}

static void qi_mat_mul(int m, int k, int n, const QiMat6 *A, const QiMat6 *B, QiMat6 *out) {
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < n; ++j) {
            Qi s = qi_zero();
            for (int t = 0; t < k; ++t) s = qi_add(s, qi_mul(A->a[i][t], B->a[t][j]));
            out->a[i][j] = s;
        }
}

static void qi_mat_dag(int m, int n, const QiMat6 *A, QiMat6 *out) {
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < n; ++j)
            out->a[j][i] = qi_conj(A->a[i][j]);
}

static int qi_mat_inv(int n, const QiMat6 *A, QiMat6 *out) {
    Qi M[6][12];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            M[i][j] = A->a[i][j];
            M[i][n + j] = (i == j) ? qi_one() : qi_zero();
        }
    for (int c = 0; c < n; ++c) {
        int piv = -1;
        for (int r = c; r < n; ++r) if (!qi_is_zero(M[r][c])) { piv = r; break; }
        if (piv < 0) return 0;
        if (piv != c) {
            for (int j = 0; j < 2 * n; ++j) {
                Qi tmp = M[c][j]; M[c][j] = M[piv][j]; M[piv][j] = tmp;
            }
        }
        Qi invp = qi_inv(M[c][c]);
        for (int j = 0; j < 2 * n; ++j) M[c][j] = qi_mul(M[c][j], invp);
        for (int r = 0; r < n; ++r) {
            if (r != c && !qi_is_zero(M[r][c])) {
                Qi f = M[r][c];
                for (int j = 0; j < 2 * n; ++j) M[r][j] = qi_sub(M[r][j], qi_mul(f, M[c][j]));
            }
        }
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            out->a[i][j] = M[i][n + j];
    return 1;
}

static Qi qi_mat_det(int n, const QiMat6 *A) {
    Qi M[6][6];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            M[i][j] = A->a[i][j];
    Qi det = qi_one();
    for (int c = 0; c < n; ++c) {
        int piv = -1;
        for (int r = c; r < n; ++r) if (!qi_is_zero(M[r][c])) { piv = r; break; }
        if (piv < 0) return qi_zero();
        if (piv != c) {
            for (int j = c; j < n; ++j) {
                Qi tmp = M[c][j]; M[c][j] = M[piv][j]; M[piv][j] = tmp;
            }
            det = qi_neg(det);
        }
        det = qi_mul(det, M[c][c]);
        Qi invp = qi_inv(M[c][c]);
        for (int r = c + 1; r < n; ++r) {
            if (!qi_is_zero(M[r][c])) {
                Qi f = qi_mul(M[r][c], invp);
                for (int j = c; j < n; ++j) M[r][j] = qi_sub(M[r][j], qi_mul(f, M[c][j]));
            }
        }
    }
    return det;
}

static void emit_coupler_qi_section(void) {
    printf("  \"coupler_qi_certifier\": {\n");

    /* --- Scenario A: 6-port weight-6 check-star + 2 internal modes --- */
    {
        QiMat6 Y_PP = qimat_zero(), Y_PI = qimat_zero(), Y_IP = qimat_zero(), Y_II = qimat_zero();
        QiMat6 invYII = qimat_zero(), tmp1 = qimat_zero(), tmp2 = qimat_zero(), Y_eff = qimat_zero();
        QiMat6 IpY = qimat_zero(), ImY = qimat_zero(), invIpY = qimat_zero(), invIpYd = qimat_zero();
        QiMat6 S = qimat_zero(), Sd = qimat_zero(), SdS = qimat_zero(), Yd = qimat_zero();
        QiMat6 H = qimat_zero(), P = qimat_zero(), rhs1 = qimat_zero(), rhs2 = qimat_zero();

        for (int i = 0; i < 6; ++i) Y_PP.a[i][i] = qi_make(q_i64(1, 2), q_i64(1, 4));
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                if (i != j) {
                    Y_PP.a[i][j] = qi_make(q_zero(), q_i64(1, 16));
                    Y_PP.a[3 + i][3 + j] = qi_make(q_zero(), q_i64(1, 16));
                }
        for (int i = 0; i < 6; ++i) {
            Y_PI.a[i][0] = qi_make(q_zero(), q_i64(1, 4));
            Y_PI.a[i][1] = qi_make(q_zero(), (i < 3) ? q_i64(1, 8) : q_i64(-1, 8));
            Y_IP.a[0][i] = Y_PI.a[i][0];
            Y_IP.a[1][i] = Y_PI.a[i][1];
        }
        Y_II.a[0][0] = qi_make(q_i64(1, 5), q_i64(3, 2));
        Y_II.a[1][1] = qi_make(q_i64(1, 4), q_i64(-5, 4));
        Y_II.a[0][1] = qi_make(q_zero(), q_i64(1, 6));
        Y_II.a[1][0] = qi_make(q_zero(), q_i64(1, 6));

        int inv_ok = qi_mat_inv(2, &Y_II, &invYII);
        qi_mat_mul(2, 2, 6, &invYII, &Y_IP, &tmp1);
        qi_mat_mul(6, 2, 6, &Y_PI, &tmp1, &tmp2);
        for (int i = 0; i < 6; ++i)
            for (int j = 0; j < 6; ++j)
                Y_eff.a[i][j] = qi_sub(Y_PP.a[i][j], tmp2.a[i][j]);

        int recip_ok = 1;
        for (int i = 0; i < 6; ++i)
            for (int j = 0; j < 6; ++j)
                if (!qi_eq(Y_eff.a[i][j], Y_eff.a[j][i])) recip_ok = 0;

        for (int i = 0; i < 6; ++i)
            for (int j = 0; j < 6; ++j) {
                Qi id = (i == j) ? qi_one() : qi_zero();
                IpY.a[i][j] = qi_add(id, Y_eff.a[i][j]);
                ImY.a[i][j] = qi_sub(id, Y_eff.a[i][j]);
            }
        inv_ok = inv_ok && qi_mat_inv(6, &IpY, &invIpY);
        qi_mat_mul(6, 6, 6, &ImY, &invIpY, &S);
        qi_mat_dag(6, 6, &S, &Sd);
        qi_mat_mul(6, 6, 6, &Sd, &S, &SdS);
        qi_mat_dag(6, 6, &Y_eff, &Yd);
        for (int i = 0; i < 6; ++i)
            for (int j = 0; j < 6; ++j) {
                Qi id = (i == j) ? qi_one() : qi_zero();
                H.a[i][j] = qi_add(Y_eff.a[i][j], Yd.a[i][j]);
                P.a[i][j] = qi_sub(id, SdS.a[i][j]);
            }
        qi_mat_dag(6, 6, &invIpY, &invIpYd);
        qi_mat_mul(6, 6, 6, &H, &invIpY, &rhs1);
        qi_mat_mul(6, 6, 6, &invIpYd, &rhs1, &rhs2);
        Qi two = qi_make(q_i64(2, 1), q_zero());
        int cayley_ok = 1;
        for (int i = 0; i < 6; ++i)
            for (int j = 0; j < 6; ++j)
                if (!qi_eq(P.a[i][j], qi_mul(two, rhs2.a[i][j]))) cayley_ok = 0;

        Qi hm[6], pm[6];
        int all_h_pos = 1, all_p_pos = 1;
        for (int k = 1; k <= 6; ++k) {
            hm[k - 1] = qi_mat_det(k, &H);
            pm[k - 1] = qi_mat_det(k, &P);
            if (!q_is_zero(hm[k - 1].im) || hm[k - 1].re.num.sign <= 0) all_h_pos = 0;
            if (!q_is_zero(pm[k - 1].im) || pm[k - 1].re.num.sign <= 0) all_p_pos = 0;
        }

        printf("    \"scenario_a_weight6_check_star\": {\n");
        printf("      \"ports\": 6,\n");
        printf("      \"internal_modes\": 2,\n");
        printf("      \"y_ii_invertible\": %s,\n", inv_ok ? "true" : "false");
        printf("      \"y_pp_0_3_is_zero\": %s,\n", qi_is_zero(Y_PP.a[0][3]) ? "true" : "false");
        printf("      \"reciprocity_exact\": %s,\n", recip_ok ? "true" : "false");
        printf("      \"cayley_identity_exact\": %s,\n", cayley_ok ? "true" : "false");
        printf("      \"y_eff_0_3\": [\""); q_print(Y_eff.a[0][3].re); printf("\", \""); q_print(Y_eff.a[0][3].im); printf("\"],\n");
        printf("      \"s_0_3\": [\""); q_print(S.a[0][3].re); printf("\", \""); q_print(S.a[0][3].im); printf("\"],\n");
        printf("      \"crosstalk_s03_norm_sq\": \""); q_print(qi_norm2(S.a[0][3])); printf("\",\n");
        printf("      \"h_sylvester_minors\": [");
        for (int k = 0; k < 6; ++k) {
            printf("\""); q_print(hm[k].re); printf("\"%s", (k < 5) ? ", " : "");
        }
        printf("],\n");
        printf("      \"p_sylvester_minors\": [");
        for (int k = 0; k < 6; ++k) {
            printf("\""); q_print(pm[k].re); printf("\"%s", (k < 5) ? ", " : "");
        }
        printf("],\n");
        printf("      \"strictly_passive\": %s\n", (all_h_pos && all_p_pos && cayley_ok) ? "true" : "false");
        printf("    },\n");
    }

    /* --- Scenario B: Exact-Dyadic IEEE-754 Binary64 False-Passivity Witness --- */
    {
        int64_t P27 = 1LL << 27;
        int64_t M26 = 1LL << 26;
        QiMat6 Y_PP = qimat_zero(), Y_II = qimat_zero(), invYII = qimat_zero(), Y_eff = qimat_zero();
        QiMat6 IpY = qimat_zero(), ImY = qimat_zero(), invIpY = qimat_zero();
        QiMat6 S = qimat_zero(), Sd = qimat_zero(), SdS = qimat_zero(), Yd = qimat_zero();
        QiMat6 H = qimat_zero(), P = qimat_zero();

        Y_II.a[0][0] = qi_one();
        Y_II.a[1][1] = qi_one();
        Y_II.a[0][1] = qi_make(q_i64(P27 - 1, P27), q_zero());
        Y_II.a[1][0] = Y_II.a[0][1];

        Y_PP.a[0][0] = qi_make(q_i64(2 * M26 + 1, 2), q_i64(1, 2));
        Y_PP.a[1][1] = qi_make(q_i64(2 * M26 + 1, 2), q_i64(-1, 2));
        Y_PP.a[0][1] = qi_make(q_i64(-4 * M26 + 3, 4), q_zero());
        Y_PP.a[1][0] = Y_PP.a[0][1];

        Qi det_yii = qi_mat_det(2, &Y_II);
        qi_mat_inv(2, &Y_II, &invYII);
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                Y_eff.a[i][j] = qi_sub(Y_PP.a[i][j], invYII.a[i][j]);

        qi_mat_dag(2, 2, &Y_eff, &Yd);
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j) {
                Qi id = (i == j) ? qi_one() : qi_zero();
                H.a[i][j] = qi_add(Y_eff.a[i][j], Yd.a[i][j]);
                IpY.a[i][j] = qi_add(id, Y_eff.a[i][j]);
                ImY.a[i][j] = qi_sub(id, Y_eff.a[i][j]);
            }
        qi_mat_inv(2, &IpY, &invIpY);
        qi_mat_mul(2, 2, 2, &ImY, &invIpY, &S);
        qi_mat_dag(2, 2, &S, &Sd);
        qi_mat_mul(2, 2, 2, &Sd, &S, &SdS);
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j) {
                Qi id = (i == j) ? qi_one() : qi_zero();
                P.a[i][j] = qi_sub(id, SdS.a[i][j]);
            }

        Qi det_h = qi_mat_det(2, &H);
        Qi det_p = qi_mat_det(2, &P);
        Q qform = q_mul(q_i64(2, 1), q_sub(H.a[0][0].re, H.a[0][1].re));
        int exact_nonpassive = (det_yii.re.num.sign > 0 && H.a[0][0].re.num.sign > 0 &&
                                det_h.re.num.sign < 0 && det_p.re.num.sign < 0 &&
                                qform.num.sign < 0);

        uint64_t b_1 = q_to_f64_bits(q_one());
        uint64_t b_2 = q_to_f64_bits(q_i64(2, 1));
        uint64_t b_y12 = q_to_f64_bits(q_i64(P27 - 1, P27));
        uint64_t b_ypp00 = q_to_f64_bits(q_i64(2 * M26 + 1, 2));
        uint64_t b_ypp01 = q_to_f64_bits(q_i64(-4 * M26 + 3, 4));
        int zero_in_err = q_eq(f64_bits_to_q(b_y12), q_i64(P27 - 1, P27)) &&
                          q_eq(f64_bits_to_q(b_ypp00), q_i64(2 * M26 + 1, 2)) &&
                          q_eq(f64_bits_to_q(b_ypp01), q_i64(-4 * M26 + 3, 4));
        uint64_t b_det = f64_sub(f64_mul(b_1, b_1), f64_mul(b_y12, b_y12));
        uint64_t b_h00 = f64_sub(f64_mul(b_2, b_ypp00), f64_mul(b_2, f64_div(b_1, b_det)));
        uint64_t b_h01 = f64_add(f64_mul(b_2, b_ypp01), f64_mul(b_2, f64_div(b_y12, b_det)));
        uint64_t b_deth = f64_sub(f64_mul(b_h00, b_h00), f64_mul(b_h01, b_h01));
        Q q_f64_h00 = f64_bits_to_q(b_h00);
        Q q_f64_deth = f64_bits_to_q(b_deth);
        int f64_false_passive = (q_f64_h00.num.sign > 0 && q_f64_deth.num.sign > 0);

        printf("    \"scenario_b_dyadic_false_passivity\": {\n");
        printf("      \"zero_input_quantization_error\": %s,\n", zero_in_err ? "true" : "false");
        printf("      \"exact_det_y_ii\": \""); q_print(det_yii.re); printf("\",\n");
        printf("      \"exact_h00\": \""); q_print(H.a[0][0].re); printf("\",\n");
        printf("      \"exact_h01\": \""); q_print(H.a[0][1].re); printf("\",\n");
        printf("      \"exact_det_h\": \""); q_print(det_h.re); printf("\",\n");
        printf("      \"exact_det_p\": \""); q_print(det_p.re); printf("\",\n");
        printf("      \"exact_quad_form_1_neg1\": \""); q_print(qform); printf("\",\n");
        printf("      \"exact_passive\": %s,\n", exact_nonpassive ? "false" : "true");
        printf("      \"f64_det_y_ii_hex\": \"%016llx\",\n", (unsigned long long)b_det);
        printf("      \"f64_h00_hex\": \"%016llx\",\n", (unsigned long long)b_h00);
        printf("      \"f64_h01_hex\": \"%016llx\",\n", (unsigned long long)b_h01);
        printf("      \"f64_det_h_hex\": \"%016llx\",\n", (unsigned long long)b_deth);
        printf("      \"f64_false_passive\": %s,\n", f64_false_passive ? "true" : "false");
        printf("      \"divergence_certified\": %s\n", (exact_nonpassive && f64_false_passive && zero_in_err) ? "true" : "false");
        printf("    },\n");
    }

    /* --- Scenario C: Exact Symmetric Parasitic Resonance Pole (9/49, 15/49, 25/49) --- */
    {
        QiMat6 Y_II = qimat_zero();
        Y_II.a[0][0] = qi_make(q_zero(), q_i64(9, 49));
        Y_II.a[0][1] = qi_make(q_zero(), q_i64(15, 49));
        Y_II.a[1][0] = qi_make(q_zero(), q_i64(15, 49));
        Y_II.a[1][1] = qi_make(q_zero(), q_i64(25, 49));
        Qi det_c = qi_mat_det(2, &Y_II);
        Qi v0 = qi_make(q_i64(5, 1), q_zero());
        Qi v1 = qi_make(q_i64(-3, 1), q_zero());
        Qi res0 = qi_add(qi_mul(Y_II.a[0][0], v0), qi_mul(Y_II.a[0][1], v1));
        Qi res1 = qi_add(qi_mul(Y_II.a[1][0], v0), qi_mul(Y_II.a[1][1], v1));
        int null_ok = qi_is_zero(res0) && qi_is_zero(res1);
        int pole_ok = qi_is_zero(det_c) && null_ok;

        uint64_t b_49 = q_to_f64_bits(q_i64(49, 1));
        uint64_t b_a00 = f64_div(q_to_f64_bits(q_i64(9, 1)), b_49);
        uint64_t b_a01 = f64_div(q_to_f64_bits(q_i64(15, 1)), b_49);
        uint64_t b_a11 = f64_div(q_to_f64_bits(q_i64(25, 1)), b_49);
        uint64_t b_detc = f64_sub(f64_mul(b_a01, b_a01), f64_mul(b_a00, b_a11));
        int f64_spurious = ((b_detc & 0x7fffffffffffffffULL) != 0ULL);

        printf("    \"scenario_c_parasitic_resonance_pole\": {\n");
        printf("      \"exact_det_y_ii\": [\"0\", \"0\"],\n");
        printf("      \"exact_null_vector\": [5, -3],\n");
        printf("      \"exact_null_residual_zero\": %s,\n", null_ok ? "true" : "false");
        printf("      \"exact_pole_detected\": %s,\n", pole_ok ? "true" : "false");
        printf("      \"f64_det_y_ii_re_hex\": \"%016llx\",\n", (unsigned long long)b_detc);
        printf("      \"f64_spurious_nonsingular\": %s,\n", f64_spurious ? "true" : "false");
        printf("      \"divergence_certified\": %s\n", (pole_ok && f64_spurious) ? "true" : "false");
        printf("    }\n");
    }

    printf("  }\n");
}

/* ========================================================================= */
/* 9. Orbit Symmetry Self-Check & Main Entrypoint                            */
/* ========================================================================= */

static void emit_orbit_self_check(void) {
    /* Compare BB [[72, 12, 6]] WITH vs WITHOUT orbit symmetry breaking. */
    const CodeSpec *sp = &g_codes[5]; /* BB_72_12_6 */
    CSSCode C;
    int aut_ok = 1;
    build_code_from_spec(sp, &C, &aut_ok);
    RREF rx, rz;
    compute_rref(C.hx, C.mx, C.n, &rx);
    compute_rref(C.hz, C.mz, C.n, &rz);

    DistResult with_sym = run_exact_dist_side(C.hz, C.mz, &rx, C.n, C.n_orbits,
                                              C.orbit_id, C.orbit_rep, 10, 10000000ULL);
    int triv_id[MAX_N], triv_rep[MAX_N];
    for (int i = 0; i < C.n; ++i) { triv_id[i] = i; triv_rep[i] = i; }
    DistResult no_sym = run_exact_dist_side(C.hz, C.mz, &rx, C.n, C.n,
                                            triv_id, triv_rep, 10, 10000000ULL);
    Q ratio = q_i64((int64_t)no_sym.nodes, (int64_t)with_sym.nodes);
    int agree = (with_sym.exact && no_sym.exact && with_sym.d_ub == no_sym.d_ub && with_sym.d_ub == 6);

    printf("  \"orbit_symmetry_self_check\": {\n");
    printf("    \"code\": \"BB_72_12_6\",\n");
    printf("    \"orbits_with_symmetry\": %d,\n", C.n_orbits);
    printf("    \"orbits_without_symmetry\": %d,\n", C.n);
    printf("    \"d_with_symmetry\": %d,\n", with_sym.d_ub);
    printf("    \"d_without_symmetry\": %d,\n", no_sym.d_ub);
    printf("    \"nodes_with_symmetry\": %llu,\n", (unsigned long long)with_sym.nodes);
    printf("    \"nodes_without_symmetry\": %llu,\n", (unsigned long long)no_sym.nodes);
    printf("    \"node_reduction_factor_exact\": \""); q_print(ratio); printf("\",\n");
    printf("    \"distances_agree\": %s\n", agree ? "true" : "false");
    printf("  },\n");
}

int main(int argc, char **argv) {
    int deep_mode = 0;
    if (argc == 2 && strcmp(argv[1], "--deep") == 0) {
        deep_mode = 1;
    } else if (argc != 1) {
        fprintf(stderr, "Usage: %s [--deep]\n", argv[0]);
        return 2;
    }

    int n_codes = (int)(sizeof(g_codes) / sizeof(g_codes[0]));
    printf("{\n");
    printf("  \"schema_version\": \"qldpc-exact-certifier/v1\",\n");
    printf("  \"mode\": \"%s\",\n", deep_mode ? "deep" : "standard");

    printf("  \"benchmarks\": [\n");
    for (int i = 0; i < n_codes; ++i) {
        if (strcmp(g_codes[i].section, "benchmark") != 0) continue;
        int is_last = (i + 1 >= n_codes || strcmp(g_codes[i + 1].section, "benchmark") != 0);
        emit_code_json(&g_codes[i], deep_mode, is_last);
    }
    printf("  ],\n");

    emit_orbit_self_check();

    printf("  \"tier1_discoveries\": [\n");
    for (int i = 0; i < n_codes; ++i) {
        if (strcmp(g_codes[i].section, "tier1") != 0) continue;
        int is_last = (i + 1 >= n_codes || strcmp(g_codes[i + 1].section, "tier1") != 0);
        emit_code_json(&g_codes[i], deep_mode, is_last);
    }
    printf("  ],\n");

    printf("  \"tier2_frontier\": [\n");
    for (int i = 0; i < n_codes; ++i) {
        if (strcmp(g_codes[i].section, "tier2") != 0) continue;
        int is_last = (i + 1 >= n_codes || strcmp(g_codes[i + 1].section, "tier2") != 0);
        emit_code_json(&g_codes[i], deep_mode, is_last);
    }
    printf("  ],\n");

    emit_farkas_section();
    emit_null_control_section();
    emit_coupler_qi_section();

    printf("}\n");

    if (g_bi_overflow) {
        fprintf(stderr, "FATAL: BigInt overflow\n");
        return 1;
    }
    return 0;
}
