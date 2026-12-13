/* Instantiated once per vector width. Each 64-bit lane carries an entire
   vertex set for one graph. Each 32-bit lane carries one dart of a map. */
typedef uint64_t NAME(Words) __attribute__((vector_size(BYTES)));
typedef int NAME(Darts) __attribute__((vector_size(BYTES)));
#define WordsV NAME(Words)
#define DartsV NAME(Darts)
#define GRAPHS (BYTES / 8)
#define INDICES (BYTES / 4)

static TARGET inline WordsV NAME(population)(WordsV x)
{
    x -= (x >> 1) & UINT64_C(0x5555555555555555);
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4)) & UINT64_C(0x0f0f0f0f0f0f0f0f);
    x += x >> 8;
    x += x >> 16;
    x += x >> 32;
    return x & 127;
}

static TARGET inline uint64_t NAME(merge)(WordsV x)
{
    uint64_t any = 0;
    for (unsigned l = 0; l < GRAPHS; ++l)
        any |= x[l];
    return any;
}

/* Load a row only if some graph needs it, then mask inactive lanes. */
static TARGET inline WordsV NAME(neighbors)(const WordsV *row, WordsV frontier)
{
    WordsV result = {0};
    for (uint64_t pending = NAME(merge)(frontier); pending; pending &= pending - 1) {
        unsigned i = (unsigned)__builtin_ctzll(pending);
        result |= row[i] & (WordsV)((frontier & bit(i)) != 0);
    }
    return result;
}

static TARGET void NAME(graphs)(const Graph *a, Result *out, unsigned count)
{
    for (unsigned k = 0; k < count; k += GRAPHS) {
        unsigned live = count - k < GRAPHS ? count - k : GRAPHS, height = 0;
        WordsV rows[ORDER], mask, seed, n, unseen;
        for (unsigned l = 0; l < GRAPHS; ++l) {
            const Graph *g = &a[k + (l < live ? l : 0)];
            n[l] = g->n;
            mask[l] = g->mask;
            seed[l] = bit(g->seed);
            unseen[l] = universe(g->n);
            if (height < g->n)
                height = g->n;
        }
        WordsV sum = {0}, tri = {0}, square = {0};
        for (unsigned i = 0; i < height; ++i) {
            WordsV x;
            for (unsigned l = 0; l < GRAPHS; ++l)
                x[l] = i < n[l] ? a[k + (l < live ? l : 0)].row[i] : 0;
            rows[i] = x;
            sum += NAME(population)(x);
            for (unsigned j = 0; j < i; ++j) {
                WordsV both = x & rows[j];
                tri += ((x >> j) & 1) & (WordsV)(both != 0);
                square -= (WordsV)((both & (both - 1)) != 0);
            }
        }

        /* On each component, breadth-first levels give a 2-coloring by
           parity iff no level contains an internal edge. Start a fresh
           component independently in each lane whose frontier is empty. */
        WordsV frontier = {0}, conflict = {0};
        while (NAME(merge)(unseen)) {
            frontier |= (unseen & -unseen) & (WordsV)(frontier == 0);
            unseen &= ~frontier;
            WordsV next = NAME(neighbors)(rows, frontier);
            conflict |= next & frontier;
            frontier = next & unseen;
        }
        WordsV bip = (WordsV)(conflict == 0);
        WordsV euler = (WordsV)(n < 3) |
            ((WordsV)(sum <= 6*n - 12) & (~bip | (WordsV)(sum <= 4*n - 8)));

        frontier = seed;
        WordsV reached = seed;
        while (NAME(merge)(frontier)) {
            frontier = NAME(neighbors)(rows, frontier) & mask & ~reached;
            reached |= frontier;
        }
        for (unsigned l = 0; l < live; ++l)
            out[k+l] = (Result){tri[l], square[l], bip[l] & 1, sum[l],
                               euler[l] & 1, reached[l]};
    }
}

/* For each cycle, only upward steps or fixed points could start at
   the smallest dart. Visit those lanes until a smaller dart, or the
   start itself, is reached. */
static TARGET inline unsigned NAME(candidates)(DartsV x)
{
#if BYTES == 32
    return (unsigned)_mm256_movemask_ps(_mm256_castsi256_ps((__m256i)x));
#else
    return _mm512_test_epi32_mask((__m512i)x, (__m512i)x);
#endif
}

static TARGET inline int NAME(leaders)(const int *p, DartsV start, DartsV x, unsigned offset)
{
    int count = 0;
    unsigned mask = NAME(candidates)(x >= start);
    while (mask) {
        int i = (int)offset + __builtin_ctz(mask);
        int j = p[i];
        while (j > i)
            j = p[j];
        count += (j == i);
        mask &= mask - 1;
    }
    return count;
}

static TARGET void NAME(maps)(const Rotation *r, Faces *out, unsigned count)
{
    DartsV initial;
    for (unsigned i = 0; i < INDICES; ++i)
        initial[i] = (int)i;
    for (unsigned k = 0; k < count; ++k, ++r, ++out) {
        /* Every input has zero-filled arrays past d. Thus in the last
           vector the padding maps through alpha to 0, and through phi to
           sigma[0]. Both are < d and cannot contribute a leader. */
        int vs = 0, es = 0, fs = 0;
        for (unsigned i = 0; i < r->d; i += INDICES) {
            DartsV a, s, p;
            memcpy(&a, r->alpha + i, BYTES);
            memcpy(&s, r->sigma + i, BYTES);
#if BYTES == 32
            p = (DartsV)_mm256_i32gather_epi32(r->sigma, (__m256i)a, 4);
#else
            p = (DartsV)_mm512_i32gather_epi32((__m512i)a, r->sigma, 4);
#endif
            memcpy(out->phi + i, &p, BYTES);
            DartsV index = initial + (int)i;
            vs += NAME(leaders)(r->sigma, index, s, i);
            /* One upward step per transposition of the checked involution. */
            es += __builtin_popcount(NAME(candidates)(a > index));
        }
        for (unsigned i = 0; i < r->d; i += INDICES) {
            DartsV p;
            memcpy(&p, out->phi + i, BYTES);
            fs += NAME(leaders)(out->phi, initial + (int)i, p, i);
        }
        out->v = vs;
        out->e = es;
        out->f = fs;
        out->g = (2 + out->e - out->f - out->v) / 2;
    }
}

#undef WordsV
#undef DartsV
#undef GRAPHS
#undef INDICES
#undef BYTES
#undef TARGET
#undef NAME
