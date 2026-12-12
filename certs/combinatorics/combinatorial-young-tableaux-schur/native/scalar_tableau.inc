/* Instantiate for each label width. Test rows, columns and the SYT alphabet. */
static LABEL SCALAR_CELL(size_t stride, const struct layout *shape, bool standard,
                         const LABEL *cells)
{
    uint32_t seen = 0;
    for (int p = 0; p < shape->n; ++p) {
        LABEL v = cells[p * stride];
        int above = shape->above[p];
        if (v < 1 || (shape->left[p] && cells[(p - 1) * stride] > v) ||
            (above >= 0 && cells[above * stride] >= v))
            return 0;
        if (standard) {
            if (v > shape->n)
                return 0;
            uint32_t bit = UINT32_C(1) << (v - 1);
            if (seen & bit)
                return 0;
            seen |= bit;
        }
    }
    return 1;
}

static void SCALAR_BATCH(size_t count, int height, const int *widths, bool standard,
                         const LABEL *cells, LABEL *out)
{
    struct layout shape;
    if (!layout(height, widths, &shape)) {
        memset(out, 0, count * sizeof(*out));
        return;
    }
    for (size_t i = 0; i < count; ++i)
        out[i] = SCALAR_CELL(count, &shape, standard, cells + i);
}

#undef LABEL
#undef SCALAR_CELL
#undef SCALAR_BATCH
