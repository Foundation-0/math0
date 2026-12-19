static TARGET void TABLE(size_t count, int height, const int *widths, bool standard,
                         const LABEL *cells, LABEL *out)
{
    struct layout shape;
    if (!layout(height, widths, &shape)) {
        memset(out, 0, count * sizeof(*out));
        return;
    }
    const size_t lanes = sizeof(V) / sizeof(*out);
    const V zero = SET(0), one = SET(1);
    size_t k = 0;
    for (; count - k >= lanes; k += lanes) {
        MASK ok = EQ(zero, zero);
        V seen = zero, previous = zero;
        for (int p = 0; p < shape.n; ++p) {
            V value = LOAD(cells + p * count + k);
            int above = shape.above[p];
            ok &= GT(value, zero);
            if (shape.left[p])
                ok &= GE(value, previous);
            if (above >= 0)
                ok &= GT(value, LOAD(cells + above * count + k));
            previous = value;
            if (standard)
                seen |= SHL(one, MINUS(value, one));
        }
        /* n cells covering all n low bits imply distinct labels in 1..n.
           Hardware shifts outside the lane width return zero. */
        if (standard)
            ok &= EQ(seen, SET((1 << shape.n) - 1));
        STORE(out + k, SELECT(ok, one, zero));
    }
    for (; k < count; ++k)
        out[k] = SCALAR(count, &shape, standard, cells + k);
}
#undef TABLE
#undef LABEL
#undef SCALAR
#undef MASK
#undef SET
#undef GT
#undef GE
#undef EQ
#undef SHL
#undef MINUS
#undef SELECT
