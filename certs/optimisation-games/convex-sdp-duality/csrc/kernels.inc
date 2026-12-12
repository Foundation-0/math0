/* One lane per independent problem. The vector multiply consumes the
 * signed low 32 bits of each lane. Every factor is an input or a TX
 * entry, so its magnitude is at most n*8192^2 < 2^31. Accumulators
 * for the triple product are bounded by n^2*8192^3 < 2^46. */
static TARGET bool BLOCK(const int64_t *x, int64_t *out, size_t stride, unsigned n)
{
    const size_t span = n*n*stride;
    const int64_t *s = x + span, *c = s + span, *t = c + span;
    V tx[SDP_ORDER], trace = ZERO();
    for (unsigned i = 0; i < n; ++i) {
        for (unsigned j = 0; j < n; ++j) {
            V xs = ZERO();
            tx[j] = ZERO();
            size_t ij = (i*n+j)*stride;
            trace = ADD(trace, MUL(LOAD(x+ij), LOAD(c+ij)));
            for (unsigned k = 0; k < n; ++k) {
                size_t ik = (i*n+k)*stride, jk = (j*n+k)*stride;
                xs = ADD(xs, MUL(LOAD(x+ik), LOAD(s+jk)));
                tx[j] = ADD(tx[j], MUL(LOAD(t+ik), LOAD(x+jk)));
            }
            STORE(out+span+ij, xs);
        }
        for (unsigned j = 0; j <= i; ++j) {
            V value = ZERO();
            for (unsigned k = 0; k < n; ++k)
                value = ADD(value, MUL(tx[k], LOAD(t+(j*n+k)*stride)));
            STORE(out+(i*n+j)*stride, value);
            if (i != j)
                STORE(out+(j*n+i)*stride, value);
        }
    }
    STORE(out+2*span, trace);
    int64_t second[SDP_ORDER * SDP_ORDER * LANES];
    for (unsigned m = 0; m < 2; ++m) {
        const int64_t *a = x + m*span;
        int64_t *dest = out + 2*span + (1+m*(n+1))*stride;
        for (unsigned i = 1; i < n; ++i) {
            for (unsigned j = 1; j <= i; ++j) {
                V diag = MUL(LOAD(a), LOAD(a+(i*n+j)*stride));
                V cross = MUL(LOAD(a+i*stride), LOAD(a+j*stride));
                STORE(second+(i*n+j)*LANES, SUB(diag, cross));
            }
        }
        for (unsigned lane = 0; lane < LANES; ++lane)
            if (!screen(a+lane, stride, n, second+lane, LANES, dest+lane))
                return false;
    }
    return true;
}
#undef BLOCK
#undef TARGET
#undef LANES
#undef V
#undef LOAD
#undef STORE
#undef ZERO
#undef MUL
#undef ADD
#undef SUB
