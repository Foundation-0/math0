/* Instantiated twice. Fixed-width vector operations compile to packed
 * 32-bit add, subtract, multiply and arithmetic shift on each target. */
__attribute__((target(TARGET)))
static void FUNCTION(const Word *w, Batch *out)
{
    typedef int32_t Vec __attribute__((vector_size(WIDTH * sizeof(int32_t))));
    const int top = digits(w) - 1;
    memset(out, 0, sizeof(*out));
    for (int h = 0; h < POINTS * w->d; h += WIDTH) {
        Vec a[DIM+2][DIGITS] = {0};
        Vec t;
        for (int k = 0; k < WIDTH; ++k) {
            t[k] = points[(h+k) % POINTS];
            if (h+k < POINTS * w->d)
                a[(h+k)/POINTS + 1][0][k] = 1;
        }
        for (int j = w->len; j > 0; --j) {
            int g = w->letter[j-1], i = abs(g);
            Vec carry = {0};
            for (int b = 0; b <= top; ++b) {
                Vec x = a[i][b], prev = a[i-1][b];
                Vec y = g > 0 ? (prev - x) * t : prev * t - x;
                y += a[i+1][b] + carry;
                a[i][b] = b == top ? y : y & (BASE-1);
                carry = y >> BITS;
            }
            if (g < 0) {
                for (int r = 1; r <= w->d; ++r) {
                    if (r == i)
                        continue;
                    carry = (Vec){0};
                    for (int b = 0; b <= top; ++b) {
                        Vec y = t * a[r][b] + carry;
                        a[r][b] = b == top ? y : y & (BASE-1);
                        carry = y >> BITS;
                    }
                }
            }
        }
        for (int r = 1; r <= w->d; ++r)
            for (int b = 0; b <= top; ++b)
                memcpy(&out->row[r][b][h], &a[r][b], sizeof(Vec));
    }
}
#undef FUNCTION
#undef TARGET
#undef WIDTH
