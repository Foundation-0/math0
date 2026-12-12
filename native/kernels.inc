/* Instantiate the same traversal for scalar, four-lane and eight-lane words.
   Every term advances all eight rows. No lane reduction changes summation
   order. Input construction bounds every signed intermediate. */
static TARGET void DOT(const struct packed *p, int64_t *out)
{
    for (int b = 0; b < p->blocks; ++b) {
        WORD sum[LANES / WIDTH];
        for (int i = 0; i < LANES / WIDTH; ++i)
            sum[i] = BROADCAST(0);
        for (int t = p->offset[b]; t < p->offset[b + 1]; ++t) {
            const struct term *row = &p->terms[t];
            for (int i = 0; i < LANES / WIDTH; ++i) {
                WORD a = LOAD(row->left + i * WIDTH);
                WORD c = LOAD(row->right + i * WIDTH);
                sum[i] = ADD(sum[i], MUL(a, c));
            }
        }
        for (int i = 0; i < LANES / WIDTH; ++i)
            STORE(out + i * WIDTH, sum[i]);
        out += LANES;
    }
}

/* Store each individual value as well as the product. A vanishing factor
   at a root of unity must not hide an incorrect evaluation of another. */
static TARGET void EVALUATE(const struct horner *p, int64_t *out)
{
    for (int b = 0; b < p->batches; ++b) {
        const struct batch *batch = &p->input[b];
        const struct factors *f = &p->factors[batch->n];
        WORD x[LANES / WIDTH], product[LANES / WIDTH];
        for (int i = 0; i < LANES / WIDTH; ++i) {
            x[i] = LOAD(batch->x + i * WIDTH);
            product[i] = BROADCAST(1);
        }
        for (int j = 0; j < f->count; ++j) {
            const struct polynomial *poly = &p->phi[f->index[j]];
            WORD y[LANES / WIDTH];
            for (int i = 0; i < LANES / WIDTH; ++i)
                y[i] = BROADCAST(poly->coeff[poly->degree]);
            for (int k = poly->degree - 1; k >= 0; --k) {
                WORD c = BROADCAST(poly->coeff[k]);
                for (int i = 0; i < LANES / WIDTH; ++i)
                    y[i] = ADD(MUL(y[i], x[i]), c);
            }
            for (int i = 0; i < LANES / WIDTH; ++i) {
                product[i] = MUL(product[i], y[i]);
                STORE(out + i * WIDTH, y[i]);
            }
            out += LANES;
        }
        for (int i = 0; i < LANES / WIDTH; ++i)
            STORE(out + i * WIDTH, product[i]);
        out += LANES;
    }
}

#undef TARGET
#undef DOT
#undef EVALUATE
#undef WORD
#undef WIDTH
#undef BROADCAST
#undef LOAD
#undef STORE
#undef ADD
#undef MUL
