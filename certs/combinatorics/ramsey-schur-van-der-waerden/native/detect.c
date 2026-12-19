#include "kernels.h"

#include <string.h>

#if defined(__AVX512F__)
#include <immintrin.h>
typedef __m512i Word;
#define IMPLEMENTATION avx512f
#define BOTH(a, b) _mm512_and_si512(a, b)
#define FILL(i) _mm512_set1_epi64(i)
#define SUB(a, b) _mm512_sub_epi64(a, b)
#define SHR(a, i) _mm512_srl_epi64(a, _mm_cvtsi32_si128((int)(i)))
#elif defined(__AVX2__)
#include <immintrin.h>
typedef __m256i Word;
#define IMPLEMENTATION avx2
#define BOTH(a, b) _mm256_and_si256(a, b)
#define FILL(i) _mm256_set1_epi64x(i)
#define SUB(a, b) _mm256_sub_epi64(a, b)
#define SHR(a, i) _mm256_srl_epi64(a, _mm_cvtsi32_si128((int)(i)))
#else
typedef uint64_t Word;
#define IMPLEMENTATION scalar
#define BOTH(a, b) ((a) & (b))
#define FILL(i) ((Word)(i))
#define SUB(a, b) ((a) - (b))
#define SHR(a, i) ((a) >> (i))
#endif

enum { WIDTH = sizeof(Word) / sizeof(uint64_t) };

/* Copy the representation without aliasing or alignment assumptions. */
static inline Word load(const Batch *src, unsigned lane)
{
    Word value;
    memcpy(&value, &src->bits[lane], sizeof(value));
    return value;
}

static inline void store(Batch *dst, unsigned lane, Word value)
{
    memcpy(&dst->bits[lane], &value, sizeof(value));
}

static inline Word present(Word row, unsigned index)
{
    return SUB(FILL(0), BOTH(SHR(row, index), FILL(1)));
}

/* All bits from index onwards. The largest index needed is 31. */
static inline Word from(unsigned index)
{
    return FILL(-(INT64_C(1) << index));
}

static void graph(unsigned n, const Batch *adj, Cliques *out)
{
    for (unsigned lane = 0; lane < LANES; lane += WIDTH) {
        Word up[MAX_VERTICES];
        for (unsigned i = 0; i < n; ++i)
            up[i] = BOTH(load(&adj[i], lane), from(i + 1));

        unsigned pair = 0, triple = 0;
        for (unsigned i = 0; i + 2 < n; ++i) {
            for (unsigned j = i + 1; j + 1 < n; ++j) {
                Word common = BOTH(up[i], up[j]);
                Word tri = BOTH(present(up[i], j), common);
                store(&out->tri[pair++], lane, tri);
                for (unsigned k = j + 1; k + 1 < n; ++k) {
                    Word quad = BOTH(present(tri, k), BOTH(tri, up[k]));
                    store(&out->quad[triple++], lane, quad);
                }
            }
        }
    }
}

static void set(unsigned n, const Batch *members, Patterns *out)
{
    for (unsigned lane = 0; lane < LANES; lane += WIDTH) {
        Word bits = load(members, lane);
        for (unsigned d = 1; 2 * d < n; ++d) {
            Word pair = BOTH(bits, SHR(bits, d));
            Word three = BOTH(pair, SHR(bits, 2 * d));
            store(&out->ap3[d - 1], lane, three);
            if (3 * d < n) {
                Word four = BOTH(three, SHR(bits, 3 * d));
                store(&out->ap4[d - 1], lane, four);
            }
        }
        for (unsigned x = 1; 2 * x <= n; ++x) {
            Word sums = BOTH(bits, SHR(bits, x));
            Word valid = BOTH(present(bits, x - 1), from(x - 1));
            store(&out->sum[x - 1], lane, BOTH(sums, valid));
        }
    }
}

#define NAME_IMPL(k) #k
#define NAME(k) NAME_IMPL(k)
const Kernel IMPLEMENTATION = {NAME(IMPLEMENTATION), graph, set};
