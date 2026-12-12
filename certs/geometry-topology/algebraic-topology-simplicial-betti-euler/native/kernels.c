#include "engine.h"

#include <immintrin.h>
#include <stddef.h>

/* Each product coefficient sums at most six numbers in {-1,0,1}.
   A signed Euler sum has absolute value at most LEVELS * WIDTH. */
static void product(int n, int m, const int32_t *const col[],
                    const int sign[], int32_t *out) {
    for (int i = 0; i < n; ++i) {
        int value = 0;
        for (int j = 0; j < m; ++j)
            value += sign[j] * col[j][i];
        out[i] = value;
    }
}

static void add(int n, uint64_t *x, const uint64_t *y) {
    for (int i = 0; i < n; ++i)
        x[i] ^= y[i];
}

static void euler(int n, const int32_t *mask, int sign, int chi[PARTS]) {
    for (int i = 0; i < n; ++i) {
        int a = mask[i] & 1, b = mask[i] >> 1;
        chi[UNION] += sign * (a | b);
        chi[LEFT]  += sign * a;
        chi[RIGHT] += sign * b;
        chi[BOTH]  += sign * (a & b);
    }
}

#define AVX2 __attribute__((target("avx2")))
#define AVX512 __attribute__((target("avx512f")))

AVX2 static void product8(int n, int m, const int32_t *const col[],
                          const int sign[], int32_t *out) {
    int i = 0;
    for (; i + 8 <= n; i += 8) {
        __m256i sum = _mm256_setzero_si256();
        for (int j = 0; j < m; ++j) {
            __m256i v = _mm256_loadu_si256((const __m256i_u *)(col[j] + i));
            sum = _mm256_add_epi32(sum, _mm256_sign_epi32(v, _mm256_set1_epi32(sign[j])));
        }
        _mm256_storeu_si256((__m256i_u *)(out + i), sum);
    }
    for (; i < n; ++i) {
        int value = 0;
        for (int j = 0; j < m; ++j)
            value += sign[j] * col[j][i];
        out[i] = value;
    }
}

AVX512 static void product16(int n, int m, const int32_t *const col[],
                            const int sign[], int32_t *out) {
    for (int i = 0; i < n; i += 16) {
        __mmask16 lanes = n-i >= 16 ? 0xffffu : (1u << (n-i)) - 1u;
        __m512i sum = _mm512_setzero_si512();
        for (int j = 0; j < m; ++j) {
            __m512i v = _mm512_maskz_loadu_epi32(lanes, col[j] + i);
            sum = sign[j] > 0 ? _mm512_add_epi32(sum, v) : _mm512_sub_epi32(sum, v);
        }
        _mm512_mask_storeu_epi32(out + i, lanes, sum);
    }
}

AVX2 static void add4(int n, uint64_t *x, const uint64_t *y) {
    int i = 0;
    for (; i + 4 <= n; i += 4) {
        __m256i a = _mm256_loadu_si256((const __m256i_u *)(x + i));
        __m256i b = _mm256_loadu_si256((const __m256i_u *)(y + i));
        _mm256_storeu_si256((__m256i_u *)(x + i), _mm256_xor_si256(a, b));
    }
    add(n-i, x+i, y+i);
}

AVX512 static void add8(int n, uint64_t *x, const uint64_t *y) {
    int i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512i a = _mm512_loadu_si512(x + i);
        __m512i b = _mm512_loadu_si512(y + i);
        _mm512_storeu_si512(x + i, _mm512_xor_si512(a, b));
    }
    if (i < n) {
        __mmask8 lanes = (1u << (n-i)) - 1u;
        __m512i a = _mm512_maskz_loadu_epi64(lanes, x + i);
        __m512i b = _mm512_maskz_loadu_epi64(lanes, y + i);
        _mm512_mask_storeu_epi64(x + i, lanes, _mm512_xor_si512(a, b));
    }
}

AVX2 static void euler8(int n, const int32_t *mask, int sign, int chi[PARTS]) {
    __m256i zero = _mm256_setzero_si256(), one = _mm256_set1_epi32(1);
    __m256i total[PARTS] = {zero, zero, zero, zero};
    int i = 0;
    for (; i + 8 <= n; i += 8) {
        __m256i m = _mm256_loadu_si256((const __m256i_u *)(mask + i));
        __m256i a = _mm256_and_si256(m, one), b = _mm256_srli_epi32(m, 1);
        total[UNION] = _mm256_add_epi32(total[UNION], _mm256_or_si256(a, b));
        total[LEFT]  = _mm256_add_epi32(total[LEFT], a);
        total[RIGHT] = _mm256_add_epi32(total[RIGHT], b);
        total[BOTH]  = _mm256_add_epi32(total[BOTH], _mm256_and_si256(a, b));
    }
    for (int j = 0; j < PARTS; ++j) {
        int32_t lanes[8];
        _mm256_storeu_si256((__m256i_u *)lanes, total[j]);
        for (int r = 0; r < 8; ++r)
            chi[j] += sign * lanes[r];
    }
    euler(n-i, mask+i, sign, chi);
}

AVX512 static void euler16(int n, const int32_t *mask, int sign, int chi[PARTS]) {
    __m512i zero = _mm512_setzero_si512(), one = _mm512_set1_epi32(1);
    __m512i total[PARTS] = {zero, zero, zero, zero};
    for (int i = 0; i < n; i += 16) {
        __mmask16 lanes = n-i >= 16 ? 0xffffu : (1u << (n-i)) - 1u;
        __m512i m = _mm512_maskz_loadu_epi32(lanes, mask + i);
        __m512i a = _mm512_and_si512(m, one), b = _mm512_srli_epi32(m, 1);
        total[UNION] = _mm512_add_epi32(total[UNION], _mm512_or_si512(a, b));
        total[LEFT]  = _mm512_add_epi32(total[LEFT], a);
        total[RIGHT] = _mm512_add_epi32(total[RIGHT], b);
        total[BOTH]  = _mm512_add_epi32(total[BOTH], _mm512_and_si512(a, b));
    }
    for (int j = 0; j < PARTS; ++j)
        chi[j] += sign * _mm512_reduce_add_epi32(total[j]);
}

/* Eliminate from the lowest occupied row. Once a pivot is stored, its
   column is immutable. Bits preceding the current word are already zero. */
int rank_f2(const Engine *engine, int rows, int cols, uint64_t *matrix) {
    int words = (rows + 63) / 64, rank = 0;
    const uint64_t *basis[WIDTH];
    for (int i = 0; i < rows; ++i)
        basis[i] = NULL;
    for (int j = 0; j < cols; ++j) {
        uint64_t *x = matrix + j * words;
        for (int word = 0; word < words; ++word) {
            /* Keep the next pivot word out of the vector store/load chain.
               The suffix has no influence on this word's pivot decisions. */
            uint64_t head = x[word];
            while (head) {
                int pivot = 64 * word + __builtin_ctzll(head);
                const uint64_t *y = basis[pivot];
                if (!y) {
                    basis[pivot] = x;
                    ++rank;
                    break;
                }
                head ^= y[word];
                if (word+1 < words)
                    engine->add(words-word-1, x+word+1, y+word+1);
            }
            x[word] = head;
            if (head)
                break;
        }
    }
    return rank;
}

int engines(Engine out[PATHS]) {
    int n = 0;
    out[n++] = (Engine){"scalar", product, add, euler};
    if (__builtin_cpu_supports("avx2"))
        out[n++] = (Engine){"AVX2", product8, add4, euler8};
    if (__builtin_cpu_supports("avx512f"))
        out[n++] = (Engine){"AVX-512F", product16, add8, euler16};
    return n;
}
