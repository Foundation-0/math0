/* Instantiate each algorithm once per ISA. One lane holds one instance. */
static TARGET size_t LINEAR(size_t batch, uint32_t n, const uint32_t *columns,
                            const uint32_t *order, uint32_t *ranks, uint32_t *bases)
{
    size_t i = 0;
    for (; i + LANES <= batch; i += LANES) {
        VEC rows[32], rank = ZERO(), basis = ZERO();
        for (uint32_t j = 0; j < n; ++j) {
            uint32_t e = order[j];
            VEC x = LOAD(columns + e * batch + i);
            /* XOR decreases the unsigned word exactly when it clears the
               pivot (the top set bit of the stored vector). Each new row
               has zeros at every earlier pivot, so no sort is needed. */
            for (uint32_t k = 0; k < j; ++k)
                x = MINIMUM(x, XOR(x, rows[k]));
            rows[j] = x;
            MASK take = DIFFERENT(x, ZERO());
            rank = INCREMENT(rank, take);
            basis = INSERT(basis, take, e);
        }
        STORE(ranks + i, rank);
        STORE(bases + i, basis);
    }
    return i;
}

static TARGET size_t GRAPHIC(size_t batch, uint32_t n, const uint32_t *u,
                             const uint32_t *v, const uint32_t *order,
                             uint32_t *ranks, uint32_t *bases)
{
    size_t i = 0;
    for (; i + LANES <= batch; i += LANES) {
        VEC left[32], right[32], rank = ZERO(), basis = ZERO();
        for (uint32_t j = 0; j < n; ++j) {
            size_t offset = order[j] * batch + i;
            left[j] = LOAD(u + offset);
            right[j] = LOAD(v + offset);
        }
        /* Quick-find union on labels of the remaining endpoint occurrences.
           Once processed, an edge is never queried again. Equal labels
           yield a no-op even on lanes rejecting the edge. */
        for (uint32_t j = 0; j < n; ++j) {
            VEC a = left[j], b = right[j];
            MASK take = DIFFERENT(a, b);
            rank = INCREMENT(rank, take);
            basis = INSERT(basis, take, order[j]);
            for (uint32_t k = j + 1; k < n; ++k) {
                left[k] = MERGE(left[k], a, b);
                right[k] = MERGE(right[k], a, b);
            }
        }
        STORE(ranks + i, rank);
        STORE(bases + i, basis);
    }
    return i;
}

#undef TARGET
#undef LANES
#undef LINEAR
#undef GRAPHIC
#undef VEC
#undef MASK
#undef ZERO
#undef LOAD
#undef STORE
#undef MINIMUM
#undef XOR
#undef DIFFERENT
#undef INCREMENT
#undef INSERT
#undef MERGE
