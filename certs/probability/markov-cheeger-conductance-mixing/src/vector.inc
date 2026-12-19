/* Instantiate this integer kernel separately at each vector width. */
__attribute__((target(ISA)))
void FUNCTION(const Graph *g, const int32_t *masks, size_t count, int32_t *out)
{
    const Vec zero = SET(0), one = SET(1), w = SET(g->total);
    for (size_t k = 0; k < count; k += LANES) {
        const size_t left = count - k;
        const Mask valid = VALID(left);
        const Vec bits = LOAD(masks + k, valid);
        Vec inside[MAX_N], f[MAX_N], vol = zero, mean = zero;
        for (int i = 0; i < g->n; ++i) {
            const Vec degree = SET(g->degree[i]);
            inside[i] = AND(SHIFT(bits, SET(i)), one);
            f[i] = SUB(MUL(SET(2 * (i + 1)), inside[i]), SET(i + 1));
            vol = ADD(vol, MUL(degree, inside[i]));
            mean = ADD(mean, MUL(degree, f[i]));
        }
        Vec boundary = zero, tv = zero, lazy = zero, energy = SET(g->second);
        for (int i = 0; i < g->n; ++i) {
            const Vec degree = SET(g->degree[i]);
            Vec incoming = zero, image = zero;
            for (int j = 0; j < g->degree[i]; ++j) {
                const int v = g->neighbour[i][j];
                incoming = ADD(incoming, inside[v]);
                image = ADD(image, f[v]);
            }
            boundary = ADD(boundary, MUL(inside[i], SUB(degree, incoming)));
            const Vec delta = SUB(MUL(w, incoming), MUL(vol, degree));
            const Vec hold = MUL(degree, SUB(MUL(w, inside[i]), vol));
            tv = ADD(tv, ABS(delta));
            lazy = ADD(lazy, ABS(ADD(delta, hold)));
            energy = SUB(energy, MUL(f[i], image));
        }
        const Vec spread = MUL(vol, SUB(w, vol));
        const Vec margin = SUB(MUL(SET(g->denominator), boundary),
                               MUL(SET(g->numerator), vol));
        const Vec var = SUB(SET(g->total * g->second), MUL(mean, mean));
        const Vec lower = SUB(MUL(SET(2 * g->low), MUL(vol, vol)),
                              MUL(SET(g->grid), MUL(boundary, boundary)));
        const Vec upper = SUB(MUL(SET(g->grid * g->total), boundary),
                              MUL(SET(g->high), spread));
        STORE(out + k, valid, vol);
        STORE(out + count + k, valid, boundary);
        STORE(out + 2 * count + k, valid, spread);
        STORE(out + 3 * count + k, valid, margin);
        STORE(out + 4 * count + k, valid, tv);
        STORE(out + 5 * count + k, valid, lazy);
        STORE(out + 6 * count + k, valid, energy);
        STORE(out + 7 * count + k, valid, var);
        STORE(out + 8 * count + k, valid, lower);
        STORE(out + 9 * count + k, valid, upper);
    }
}
