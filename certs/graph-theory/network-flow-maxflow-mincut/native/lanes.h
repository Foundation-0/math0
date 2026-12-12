/* Instantiate once per ISA. Unsigned vector operations preserve exact signed
   divergence as two's-complement bits. The reader checks the magnitude bound.
   memcpy allows unaligned loads and stores without aliasing assumptions. */
#define Vec NAME(word)
typedef uint64_t Vec __attribute__((vector_size(WIDTH * 8)));
#define LOAD(field) NAME(load)(&(field), base)
#define STORE(field, value) NAME(store)(&(field), base, (value))
#define MASK(condition) ((Vec)(condition))

TARGET static inline Vec NAME(load)(const Row *r, size_t column)
{
    Vec x;
    memcpy(&x, r->x + column, sizeof x);
    return x;
}

TARGET static inline void NAME(store)(Row *r, size_t column, Vec x)
{
    memcpy(r->x + column, &x, sizeof x);
}

TARGET static void NAME(flow)(const Flow *p, Result *out)
{
    const Vec zero = {0};
    for (size_t base = 0; base < LANES; base += WIDTH) {
        Vec side = LOAD(p->side), value = LOAD(p->value), t = LOAD(p->sink);
        Vec error = (MASK((side & 1) == 0) | MASK((side >> t) != 0)) & PARTITION;
        Vec cut = zero, forward = zero, backward = zero;
        Vec div[VERTICES];
        for (size_t j = 0; j < p->n; ++j)
            div[j] = zero;
        for (size_t i = 0; i < p->m; ++i) {
            const Edge *e = p->edges + i;
            Vec u = LOAD(e->u), v = LOAD(e->v);
            Vec f = LOAD(e->flow), c = LOAD(e->capacity);
            Vec invalid = MASK(f > c);
            error |= invalid & BOUNDS;
            f &= ~invalid;
            Vec a = zero - ((side >> u) & 1), b = zero - ((side >> v) & 1);
            cut += c & a & ~b;
            forward |= (f ^ c) & a & ~b;
            backward |= f & b & ~a;
            /* Incidence masks handle repeated endpoints without any scatters. */
            for (size_t j = 0; j < p->n; ++j)
                div[j] += (f & MASK(u == j)) - (f & MASK(v == j));
        }

        Vec sink = zero, interior = zero;
        for (size_t j = 1; j < p->n; ++j) {
            Vec terminal = MASK(t == j);
            sink -= div[j] & terminal;
            interior |= div[j] & ~terminal;
        }
        error |= MASK(div[0] != value) & SOURCE;
        error |= MASK(sink != value) & SINK;
        error |= MASK(interior != 0) & INTERIOR;
        error |= MASK(forward != 0) & FORWARD;
        error |= MASK(backward != 0) & BACKWARD;
        error |= MASK(cut != value) & CUT_VALUE;
        STORE(out->errors, error);
        STORE(out->primal, div[0]);
        STORE(out->dual, cut);
        STORE(out->witness, sink);
    }
}

/* Per-lane population count using only shifts, masks and arithmetic. */
TARGET static inline Vec NAME(pop)(Vec x)
{
    x -= (x >> 1) & UINT64_C(0x5555555555555555);
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4)) & UINT64_C(0x0f0f0f0f0f0f0f0f);
    x += x >> 8;
    x += x >> 16;
    return (x + (x >> 32)) & 127;
}

TARGET static void NAME(matching)(const Bipartite *p, Result *out)
{
    const Vec zero = {0};
    for (size_t base = 0; base < LANES; base += WIDTH) {
        Vec left = LOAD(p->cover_l), right = LOAD(p->cover_r);
        Vec hall = LOAD(p->hall), deficit = LOAD(p->deficit);
        Vec neighbors = zero, rights = zero, missed = zero;
        Vec nonedge = zero, reused_l = zero, reused_r = zero;
        for (size_t i = 0; i < p->n; ++i) {
            Vec adj = LOAD(p->rows[i].adjacent), match = LOAD(p->rows[i].matched);
            nonedge |= match & ~adj;
            reused_l |= match & (match - 1);
            reused_r |= match & rights;
            rights |= match;
            missed |= adj & ((left & 1) - 1);
            neighbors |= adj & (zero - (hall & 1));
            left >>= 1;
            hall >>= 1;
        }
        Vec m = NAME(pop)(rights);
        Vec cover = NAME(pop)(LOAD(p->cover_l)) + NAME(pop)(right);
        Vec size = NAME(pop)(neighbors);
        Vec error = MASK(nonedge != 0) & NONEDGE;
        error |= MASK(reused_l != 0) & LEFT_REPEAT;
        error |= MASK(reused_r != 0) & RIGHT_REPEAT;
        error |= MASK((missed & ~right) != 0) & UNCOVERED;
        error |= MASK(m != cover) & CARDINALITY;
        error |= MASK(m + deficit != LOAD(p->left_size)) & DEFICIT;
        error |= MASK(size + deficit != NAME(pop)(LOAD(p->hall))) & HALL;
        STORE(out->errors, error);
        STORE(out->primal, m);
        STORE(out->dual, cover);
        STORE(out->witness, size);
    }
}
#undef MASK
#undef STORE
#undef LOAD
#undef Vec
