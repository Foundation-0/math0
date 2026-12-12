#include "kernels.h"

/* Reflexive Warshall closure from directed cover rows. */
static void closure(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->n; ++i)
        out[i] = b->rows[i] | bit(i);
    for (size_t k = 0; k < b->n; ++k)
        for (size_t i = 0; i < b->n; ++i)
            if (out[i] & bit(k))
                out[i] |= out[k];
}

/* For chains and antichains, rows[v] lists forbidden partners.
   For ideals, rows[v] lists required predecessors. */
static void conflicts(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->count; ++i) {
        uint64_t s = b->sets[i], bad = 0;
        for (size_t v = 0; v < b->n; ++v)
            if (s & bit(v))
                bad |= b->rows[v];
        out[i] = s & bad;
    }
}

static void ideals(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->count; ++i) {
        uint64_t s = b->sets[i], needed = 0;
        for (size_t v = 0; v < b->n; ++v)
            if (s & bit(v))
                needed |= b->rows[v];
        out[i] = needed & ~s;
    }
}

/* Flag missing and repeated vertices. An empty block sets every bit. */
static void partition(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->count; ++i) {
        uint64_t seen = 0, bad = 0;
        for (size_t k = 0; k < b->n; ++k) {
            uint64_t block = b->sets[k * b->count + i];
            bad |= block ? block & seen : UINT64_MAX;
            seen |= block;
        }
        out[i] = bad | (seen ^ b->rows[0]);
    }
}

/* Output bit z in word (x,y) is one exactly when the law fails. */
static void distributive(const Batch *b, uint64_t *out)
{
    const size_t n = b->n;
    for (size_t x = 0; x < n; ++x) {
        const uint8_t *mx = b->meet + x * 64;
        for (size_t y = 0; y < n; ++y) {
            const uint8_t *jy = b->join + y * 64;
            const uint8_t *jxy = b->join + mx[y] * 64;
            uint64_t failures = 0;
            for (size_t z = 0; z < n; ++z)
                failures |= (uint64_t)(mx[jy[z]] != jxy[mx[z]]) << z;
            out[x * n + y] = failures;
        }
    }
}

static void lym(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->count; ++i) {
        int64_t total = 0;
        for (size_t k = 0; k < b->n; ++k)
            if (b->sets[i] & bit(k))
                total += (int64_t)b->rows[k];
        out[i] = (uint64_t)total;
        out[i + b->count] = total <= b->scale;
    }
}

const Engine scalar = {
    "scalar", {closure, conflicts, conflicts, partition, distributive, ideals, lym}
};
