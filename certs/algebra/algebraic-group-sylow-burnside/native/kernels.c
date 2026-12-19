#include "kernels.h"

static void compose(size_t n, const Sites *left, const Sites *right,
                    Product *out, uint8_t *identity) {
    for (size_t i = 0; i < n; ++i) {
        uint8_t same = 1;
        for (int j = 0; j < WIDTH; ++j) {
            out[i].v[j] = left[i].v[right[i].v[j]];
            same &= out[i].v[j] == j;
        }
        identity[i] = same;
    }
}

static void fixed(size_t n, const Sites *words, Sites action, int64_t *out) {
    for (size_t i = 0; i < n; ++i) {
        int64_t same = 1;
        for (int j = 0; j < WIDTH; ++j)
            same &= words[i].v[action.v[j]] == words[i].v[j];
        out[i] = same;
    }
}

/* For a,b fixed, left is row ab, right is row b, outer is row a. */
static void associate(size_t n, const int64_t *table, int64_t *out) {
    for (size_t a = 0; a < n; ++a) {
        const int64_t *outer = table + a*n;
        for (size_t b = 0; b < n; ++b) {
            const int64_t *left = table + n*outer[b], *right = table + b*n;
            for (size_t c = 0; c < n; ++c)
                *out++ = left[c] - outer[right[c]];
        }
    }
}

static void residuals(const Equations *eq, int64_t *out) {
    for (size_t i = 0; i < eq->count; ++i)
        out[i] = eq->x[i] * eq->y[i] + eq->z[i] - eq->expected[i];
}

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

#define AVX2 __attribute__((target("avx2")))
#define AVX512 __attribute__((target("avx512f")))
_Static_assert(sizeof(Sites) == 8 && sizeof(Product) == 32, "packed site rows");
_Static_assert(MAX_ORDER <= 128, "packed lookup indices");

AVX2 static __m256i expand(const Sites *p) {
    return _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)p));
}

AVX2 static void compose2(size_t n, const Sites *left, const Sites *right,
                          Product *out, uint8_t *identity) {
    const __m256i id = _mm256_setr_epi32(0,1,2,3,4,5,6,7);
    for (size_t i = 0; i < n; ++i) {
        __m256i v = _mm256_permutevar8x32_epi32(expand(left+i), expand(right+i));
        _mm256_storeu_si256((__m256i *)(out+i), v);
        identity[i] = _mm256_movemask_epi8(_mm256_cmpeq_epi32(v, id)) == -1;
    }
}

AVX2 static void fixed2(size_t n, const Sites *words, Sites action, int64_t *out) {
    const __m256i perm = expand(&action);
    for (size_t i = 0; i < n; ++i) {
        __m256i v = expand(words+i);
        __m256i moved = _mm256_permutevar8x32_epi32(v, perm);
        out[i] = _mm256_movemask_epi8(_mm256_cmpeq_epi32(v, moved)) == -1;
    }
}

/* Select whole 32-bit lanes by the sign bit, without numeric conversion. */
AVX2 static __m256i select32(__m256i mask, __m256i low, __m256i high) {
    return _mm256_castps_si256(_mm256_blendv_ps(
        _mm256_castsi256_ps(low), _mm256_castsi256_ps(high), _mm256_castsi256_ps(mask)));
}

/* Up to 32 entries fit in four permutation vectors. Keeping the outer
   row in registers avoids one independent memory gather per vector. */
AVX2 static void small2(size_t n, const int64_t *table, int64_t *out) {
    int32_t indices[32][32] = {{0}};
    for (size_t a = 0; a < n; ++a)
        for (size_t b = 0; b < n; ++b)
            indices[a][b] = (int32_t)table[a*n+b];
    for (size_t a = 0; a < n; ++a) {
        const int64_t *outer = table+a*n;
        __m256i t0 = _mm256_loadu_si256((const __m256i *)indices[a]);
        __m256i t1 = _mm256_loadu_si256((const __m256i *)(indices[a]+8));
        __m256i t2 = _mm256_loadu_si256((const __m256i *)(indices[a]+16));
        __m256i t3 = _mm256_loadu_si256((const __m256i *)(indices[a]+24));
        for (size_t b = 0; b < n; ++b) {
            const int64_t *left = table + n*outer[b];
            size_t c = 0;
            for (; c+8 <= n; c += 8) {
                __m256i idx = _mm256_loadu_si256((const __m256i *)(indices[b]+c));
                __m256i bit3 = _mm256_slli_epi32(idx, 28);
                __m256i bit4 = _mm256_slli_epi32(idx, 27);
                __m256i lo = select32(bit3, _mm256_permutevar8x32_epi32(t0,idx),
                                       _mm256_permutevar8x32_epi32(t1,idx));
                __m256i hi = select32(bit3, _mm256_permutevar8x32_epi32(t2,idx),
                                       _mm256_permutevar8x32_epi32(t3,idx));
                __m256i v = select32(bit4, lo, hi);
                __m256i r0 = _mm256_cvtepi32_epi64(_mm256_castsi256_si128(v));
                __m256i r1 = _mm256_cvtepi32_epi64(_mm256_extracti128_si256(v,1));
                __m256i l0 = _mm256_loadu_si256((const __m256i *)(left+c));
                __m256i l1 = _mm256_loadu_si256((const __m256i *)(left+c+4));
                _mm256_storeu_si256((__m256i *)(out+c), _mm256_sub_epi64(l0,r0));
                _mm256_storeu_si256((__m256i *)(out+c+4), _mm256_sub_epi64(l1,r1));
            }
            for (; c < n; ++c)
                out[c] = left[c] - outer[indices[b][c]];
            out += n;
        }
    }
}

AVX2 static __m256i byte_pair(__m256i index, __m256i bit4,
                              __m256i low, __m256i high) {
    return _mm256_blendv_epi8(_mm256_shuffle_epi8(low,index),
                              _mm256_shuffle_epi8(high,index), bit4);
}

AVX2 static void store16(const int64_t *left, __m128i v, int64_t *out) {
    for (size_t i = 0; i < 16; i += 4) {
        __m256i l = _mm256_loadu_si256((const __m256i *)(left+i));
        __m256i r = _mm256_cvtepu8_epi64(v);
        _mm256_storeu_si256((__m256i *)(out+i), _mm256_sub_epi64(l,r));
        v = _mm_srli_si128(v,4);
    }
}

AVX2 static void associate2(size_t n, const int64_t *table, int64_t *out) {
    if (n <= 32) {
        small2(n, table, out);
        return;
    }
    /* The byte shuffle sees only the low nibble and the sign bit.
       Indices are below 128. The top bit of each blend mask selects
       one of eight blocks of 16 using bits 4, 5 and 6. */
    uint8_t rows[MAX_ORDER][128] = {{0}};
    for (size_t a = 0; a < n; ++a)
        for (size_t b = 0; b < n; ++b)
            rows[a][b] = (uint8_t)table[a*n+b];
    for (size_t a = 0; a < n; ++a) {
        const uint8_t *row = rows[a];
        __m256i block[8];
        for (size_t i = 0; i < 8; ++i)
            block[i] = _mm256_broadcastsi128_si256(
                _mm_loadu_si128((const __m128i *)(row+i*16)));
        for (size_t b = 0; b < n; ++b) {
            const int64_t *left = table + n*row[b];
            size_t c = 0;
            for (; c+32 <= n; c += 32) {
                __m256i idx = _mm256_loadu_si256((const __m256i *)(rows[b]+c));
                __m256i bit4 = _mm256_slli_epi16(idx,3);
                __m256i bit5 = _mm256_slli_epi16(idx,2);
                __m256i bit6 = _mm256_slli_epi16(idx,1);
                __m256i lo = _mm256_blendv_epi8(
                    byte_pair(idx,bit4,block[0],block[1]),
                    byte_pair(idx,bit4,block[2],block[3]),bit5);
                __m256i hi = _mm256_blendv_epi8(
                    byte_pair(idx,bit4,block[4],block[5]),
                    byte_pair(idx,bit4,block[6],block[7]),bit5);
                __m256i v = _mm256_blendv_epi8(lo,hi,bit6);
                store16(left+c, _mm256_castsi256_si128(v), out+c);
                store16(left+c+16, _mm256_extracti128_si256(v,1), out+c+16);
            }
            for (; c < n; ++c)
                out[c] = left[c] - row[rows[b][c]];
            out += n;
        }
    }
}

/* Signed low-dword multiplication produces full 64-bit products. */
AVX2 static void residuals2(const Equations *eq, int64_t *out) {
    size_t i = 0;
    for (; i+4 <= eq->count; i += 4) {
        __m256i x = _mm256_loadu_si256((const __m256i *)(eq->x+i));
        __m256i y = _mm256_loadu_si256((const __m256i *)(eq->y+i));
        __m256i z = _mm256_loadu_si256((const __m256i *)(eq->z+i));
        __m256i t = _mm256_loadu_si256((const __m256i *)(eq->expected+i));
        __m256i sum = _mm256_add_epi64(_mm256_mul_epi32(x,y), z);
        _mm256_storeu_si256((__m256i *)(out+i), _mm256_sub_epi64(sum,t));
    }
    for (; i < eq->count; ++i)
        out[i] = eq->x[i] * eq->y[i] + eq->z[i] - eq->expected[i];
}

AVX512 static __m512i expand_pair(const Sites *p) {
    return _mm512_cvtepu8_epi32(_mm_loadu_si128((const __m128i *)p));
}

/* Offset the second permutation to index the upper eight lanes. */
AVX512 static __m512i paired_indices(__m512i v) {
    return _mm512_mask_add_epi32(v, 0xff00, v, _mm512_set1_epi32(8));
}

AVX512 static void compose512(size_t n, const Sites *left, const Sites *right,
                             Product *out, uint8_t *identity) {
    const __m512i id = _mm512_setr_epi32(0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,7);
    size_t i = 0;
    for (; i+2 <= n; i += 2) {
        __m512i idx = paired_indices(expand_pair(right+i));
        __m512i v = _mm512_permutexvar_epi32(idx, expand_pair(left+i));
        _mm512_storeu_si512(out+i, v);
        unsigned mask = _mm512_cmpeq_epi32_mask(v, id);
        identity[i] = (mask & 255) == 255;
        identity[i+1] = (mask >> 8) == 255;
    }
    if (i < n)
        compose(1, left+i, right+i, out+i, identity+i);
}

AVX512 static void fixed512(size_t n, const Sites *words, Sites action, int64_t *out) {
    const Sites both[2] = {action, action};
    const __m512i perm = paired_indices(expand_pair(both));
    size_t i = 0;
    for (; i+2 <= n; i += 2) {
        __m512i v = expand_pair(words+i);
        unsigned mask = _mm512_cmpeq_epi32_mask(v, _mm512_permutexvar_epi32(perm,v));
        out[i] = (mask & 255) == 255;
        out[i+1] = (mask >> 8) == 255;
    }
    if (i < n)
        fixed(1, words+i, action, out+i);
}

AVX512 static void small512(size_t n, const int64_t *table, int64_t *out) {
    for (size_t a = 0; a < n; ++a) {
        const int64_t *outer = table + a*n;
        int64_t row[32] = {0};
        for (size_t j = 0; j < n; ++j)
            row[j] = outer[j];
        __m512i r0 = _mm512_loadu_si512(row), r1 = _mm512_loadu_si512(row+8);
        __m512i r2 = _mm512_loadu_si512(row+16), r3 = _mm512_loadu_si512(row+24);
        for (size_t b = 0; b < n; ++b) {
            const int64_t *left = table + n*outer[b], *right = table + b*n;
            size_t c = 0;
            for (; c+8 <= n; c += 8) {
                __m512i l = _mm512_loadu_si512(left+c);
                __m512i idx = _mm512_loadu_si512(right+c);
                __m512i lo = _mm512_permutex2var_epi64(r0,idx,r1);
                __m512i hi = _mm512_permutex2var_epi64(r2,idx,r3);
                __mmask8 upper = _mm512_cmpgt_epi64_mask(idx,_mm512_set1_epi64(15));
                __m512i r = _mm512_mask_blend_epi64(upper,lo,hi);
                _mm512_storeu_si512(out+c, _mm512_sub_epi64(l,r));
            }
            for (; c < n; ++c)
                out[c] = left[c] - outer[right[c]];
            out += n;
        }
    }
}

AVX512 static void associate512(size_t n, const int64_t *table, int64_t *out) {
    if (n <= 32) {
        small512(n, table, out);
        return;
    }
    /* Each pair of registers holds 32 entries. Bits 5 and 6 of bc
       choose the pair, the low five bits select an element within it.
       All table entries are validated in [0,119] before narrowing. */
    int32_t rows[MAX_ORDER][128] = {{0}};
    for (size_t a = 0; a < n; ++a)
        for (size_t b = 0; b < n; ++b)
            rows[a][b] = (int32_t)table[a*n+b];
    for (size_t a = 0; a < n; ++a) {
        const int32_t *row = rows[a];
        __m512i t0 = _mm512_loadu_si512(row), t1 = _mm512_loadu_si512(row+16);
        __m512i t2 = _mm512_loadu_si512(row+32), t3 = _mm512_loadu_si512(row+48);
        __m512i t4 = _mm512_loadu_si512(row+64), t5 = _mm512_loadu_si512(row+80);
        __m512i t6 = _mm512_loadu_si512(row+96), t7 = _mm512_loadu_si512(row+112);
        for (size_t b = 0; b < n; ++b) {
            const int64_t *left = table + n*row[b];
            size_t c = 0;
            for (; c+16 <= n; c += 16) {
                __m512i idx = _mm512_loadu_si512(rows[b]+c);
                __mmask16 bit5 = _mm512_test_epi32_mask(idx, _mm512_set1_epi32(32));
                __mmask16 bit6 = _mm512_test_epi32_mask(idx, _mm512_set1_epi32(64));
                __m512i lo = _mm512_mask_blend_epi32(bit5,
                    _mm512_permutex2var_epi32(t0,idx,t1), _mm512_permutex2var_epi32(t2,idx,t3));
                __m512i hi = _mm512_mask_blend_epi32(bit5,
                    _mm512_permutex2var_epi32(t4,idx,t5), _mm512_permutex2var_epi32(t6,idx,t7));
                __m512i v = _mm512_mask_blend_epi32(bit6,lo,hi);
                __m512i r0 = _mm512_cvtepi32_epi64(_mm512_castsi512_si256(v));
                __m512i r1 = _mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64(v,1));
                __m512i l0 = _mm512_loadu_si512(left+c), l1 = _mm512_loadu_si512(left+c+8);
                _mm512_storeu_si512(out+c, _mm512_sub_epi64(l0,r0));
                _mm512_storeu_si512(out+c+8, _mm512_sub_epi64(l1,r1));
            }
            for (; c < n; ++c)
                out[c] = left[c] - row[rows[b][c]];
            out += n;
        }
    }
}

AVX512 static void residuals512(const Equations *eq, int64_t *out) {
    size_t i = 0;
    for (; i+8 <= eq->count; i += 8) {
        __m512i x = _mm512_loadu_si512(eq->x+i), y = _mm512_loadu_si512(eq->y+i);
        __m512i z = _mm512_loadu_si512(eq->z+i), t = _mm512_loadu_si512(eq->expected+i);
        __m512i sum = _mm512_add_epi64(_mm512_mul_epi32(x,y), z);
        _mm512_storeu_si512(out+i, _mm512_sub_epi64(sum,t));
    }
    for (; i < eq->count; ++i)
        out[i] = eq->x[i] * eq->y[i] + eq->z[i] - eq->expected[i];
}
#endif

size_t detect(Engine engines[MAX_ENGINES]) {
    engines[0] = (Engine){"scalar", compose, fixed, associate, residuals};
    size_t n = 1;
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[n++] = (Engine){"avx2", compose2, fixed2, associate2, residuals2};
    if (__builtin_cpu_supports("avx512f"))
        engines[n++] = (Engine){"avx512f", compose512, fixed512, associate512, residuals512};
#endif
    return n;
}
