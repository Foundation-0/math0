/* Instantiate the same two kernels for one, four or eight 64-bit lanes.
 * The scalar oracles in simd.c use different algorithms. */
#define JOIN_(a, b) a##b
#define JOIN(a, b) JOIN_(a, b)
#define FN(a) JOIN(a, SUFFIX)

static TARGET void FN(cross)(const Box *box, const Block *in, Bits *out, int words)
{
    for (int i = 0; i < words; i += LANES) {
        WORD zero = {0}, edge[MAX_M], result[2];
        for (int e = 0; e < box->m; ++e)
            memcpy(&edge[e], &in->open[e][i], sizeof(WORD));

        for (int side = 0; side < 2; ++side) {
            /* Each bit propagates in its own subgraph. One sweep adds at
             * least the next distance layer on every unfinished path. */
            WORD seen[MAX_V] = {0};
            seen[0] = ~zero;
            for (int step = 1; step < box->vertices; ++step) {
                WORD changes = zero;
                for (int e = 0; e < box->m; ++e) {
                    Bond b = box->edges[side][e];
                    WORD available = side ? ~edge[e] : edge[e];
                    WORD diff = (seen[b.u] ^ seen[b.v]) & available;
                    seen[b.u] |= diff;
                    seen[b.v] |= diff;
                    changes |= diff;
                }
                if (EMPTY(changes))
                    break;
            }
            result[side] = seen[1];
        }
        WORD violations = ~(result[0] ^ result[1]);
        memcpy(&out->primal[i], &result[0], sizeof(WORD));
        memcpy(&out->dual[i], &result[1], sizeof(WORD));
        memcpy(&out->bad[i], &violations, sizeof(WORD));
    }
}

/* Multiply one 64-bit value by one unsigned 32-bit value in each lane.
 * Neither vector instruction set needs a 64 x 64 multiply. */
static TARGET inline NUMBER FN(scale)(NUMBER value, NUMBER small)
{
#if LANES == 1
    return value * small;
#else
    return LOW_PRODUCT(value, small) + HIGH(LOW_PRODUCT(LOW(value), small));
#endif
}

static TARGET void FN(evaluate)(const Table *t, const Points *p, Values *out)
{
    for (int i = 0; i < p->padded; i += LANES) {
        NUMBER a, d, z = SPLAT(1), power = z;
        memcpy(&a, p->a + i, sizeof(NUMBER));
        memcpy(&d, p->d + i, sizeof(NUMBER));
        NUMBER x = SPLAT(t->c[0][0]), y = SPLAT(t->c[1][0]);
        NUMBER joint = SPLAT(t->c[2][0]), both = SPLAT(t->c[3][0]);
        /* Homogeneous Horner evaluation at (a, d) = (a, b-a). */
        for (int k = 1; k <= t->m; ++k) {
            power = FN(scale)(power, a);
            z = FN(scale)(z, a + d);
            x = FN(scale)(x, d) + FN(scale)(power, SPLAT(t->c[0][k]));
            y = FN(scale)(y, d) + FN(scale)(power, SPLAT(t->c[1][k]));
            if (!t->crossing) {
                joint = FN(scale)(joint, d) + FN(scale)(power, SPLAT(t->c[2][k]));
                both = FN(scale)(both, d) + FN(scale)(power, SPLAT(t->c[3][k]));
            }
        }
        NUMBER first = z - x - y, second = SPLAT(0);
        if (!t->crossing) {
            /* Here b^m <= sqrt(INT64_MAX). Each operand fits in 32 bits. */
            NUMBER independent = LOW_PRODUCT(x, y);
            first = LOW_PRODUCT(joint, z) - independent;
            second = independent - LOW_PRODUCT(both, z);
        }
        memcpy(out->x + i, &x, sizeof(NUMBER));
        memcpy(out->y + i, &y, sizeof(NUMBER));
        memcpy(out->first + i, &first, sizeof(NUMBER));
        memcpy(out->second + i, &second, sizeof(NUMBER));
    }
}

#undef FN
#undef JOIN
#undef JOIN_
#undef SUFFIX
#undef TARGET
#undef WORD
#undef NUMBER
#undef LANES
#undef EMPTY
#undef SPLAT
#undef LOW_PRODUCT
#undef HIGH
#undef LOW
