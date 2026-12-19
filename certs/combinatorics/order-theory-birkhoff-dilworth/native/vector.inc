/* Included once for each SIMD width. The independent scalar code never
   includes this file. Each SIMD lane operates on a complete 64-bit mask. */
static ISA void FN(closure)(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->n; ++i)
        out[i] = b->rows[i] | bit(i);
    for (size_t i = b->n; i % LANES; ++i)
        out[i] = 0;
    for (size_t k = 0; k < b->n; ++k) {
        V kbit = SPLAT(bit(k)), reachable = SPLAT(out[k]);
        for (size_t i = 0; i < b->n; i += LANES) {
            V rows = LOAD(out + i);
            V hit = EQ(AND(rows, kbit), kbit);
            STORE(out + i, OR(rows, AND(hit, reachable)));
        }
    }
}

static ISA inline V FN(selected_rows)(const Batch *b, V sets)
{
    V need = SPLAT(0);
    for (size_t v = 0; v < b->n; ++v) {
        V flag = SPLAT(bit(v));
        V hit = EQ(AND(sets, flag), flag);
        need = OR(need, AND(hit, SPLAT(b->rows[v])));
    }
    return need;
}

static ISA void FN(conflicts)(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->count; i += LANES) {
        V sets = LOAD(b->sets + i);
        STORE(out + i, AND(sets, FN(selected_rows)(b, sets)));
    }
}

static ISA void FN(ideals)(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->count; i += LANES) {
        V sets = LOAD(b->sets + i);
        STORE(out + i, ANDNOT(sets, FN(selected_rows)(b, sets)));
    }
}

static ISA void FN(partition)(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->count; i += LANES) {
        V seen = SPLAT(0), bad = SPLAT(0);
        for (size_t k = 0; k < b->n; ++k) {
            V block = LOAD(b->sets + k * b->count + i);
            bad = OR(OR(bad, AND(seen, block)), EQ(block, SPLAT(0)));
            seen = OR(seen, block);
        }
        STORE(out + i, OR(bad, XOR(seen, SPLAT(b->rows[0]))));
    }
}

/* The stored count is padded to eight inputs, with zero masks at the end. */
static ISA void FN(lym)(const Batch *b, uint64_t *out)
{
    for (size_t i = 0; i < b->count; i += LANES) {
        V family = LOAD(b->sets + i), sum = SPLAT(0);
        for (size_t k = 0; k < b->n; ++k) {
            V flag = SPLAT(bit(k));
            V present = EQ(AND(family, flag), flag);
            sum = ADD(sum, AND(present, SPLAT(b->rows[k])));
        }
        STORE(out + i, sum);
        STORE(out + b->count + i, ANDNOT(GT(sum, SPLAT(b->scale)), SPLAT(1)));
    }
}

#undef FN
#undef ISA
#undef V
#undef LANES
#undef LOAD
#undef STORE
#undef SPLAT
#undef ADD
#undef OR
#undef AND
#undef ANDNOT
#undef XOR
#undef EQ
#undef GT
