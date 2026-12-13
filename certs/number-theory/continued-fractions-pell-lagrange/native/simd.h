/* Shared arithmetic, instantiated once for each vector width. All operations
   are independent in each 64-bit lane. vmul32 multiplies the low limbs. */
typedef struct {
    vec lo;
    vec hi;
} wide;

static inline wide product(vec x, vec y)
{
    /* Base B = 2^32. Each partial product is at most (B-1)^2. Adding
       one limb to it cannot overflow a lane. Retain both middle carries. */
    const vec bottom = vmul32(x, y);
    const vec left = vadd(vmul32(upper(x), y), upper(bottom));
    const vec right = vadd(vmul32(x, upper(y)), lower(left));
    const vec top = vmul32(upper(x), upper(y));
    const vec lo = vor(lower(bottom), shift_up(right));
    const vec hi = vadd(top, vadd(upper(left), upper(right)));
    return (wide){lo, hi};
}

static inline wide difference(wide x, wide y)
{
    const vec hi = apply_borrow(vsub(x.hi, y.hi), x.lo, y.lo);
    return (wide){vsub(x.lo, y.lo), hi};
}

static inline wide small_product(vec x, vec y)
{
    return (wide){vmul32(x, y), vzero()};
}

/* Complete a multiply-add whose low-limb product has already been added. */
static inline vec complete_step(vec partial, vec a, vec prev)
{
    const vec cross = vadd(vmul32(upper(a), prev), vmul32(a, upper(prev)));
    return vadd(partial, shift_up(cross));
}

void KERNEL(size_t n, size_t stride, const uint64_t *restrict in, uint64_t *restrict out)
{
    size_t i = 0;
    for (; n - i >= LANES; i += LANES) {
        const vec a = load(in + i);
        const vec p1 = load(in + stride + i);
        const vec p2 = load(in + 2 * stride + i);
        const vec q1 = load(in + 3 * stride + i);
        const vec q2 = load(in + 4 * stride + i);
        const vec d = load(in + 5 * stride + i);

        vec p = vadd(vmul32(a, p1), p2);
        vec q = vadd(vmul32(a, q1), q2);
        vec dq = vmul32(d, q);
        wide det, norm;
        const vec factors = vor(vor(a, p1), vor(q1, dq));
        if (fits32(vor(factors, vor(p, q)))) {
            det = difference(small_product(p, q1), small_product(p1, q));
            norm = difference(small_product(p, p), small_product(dq, q));
        } else {
            p = complete_step(p, a, p1);
            q = complete_step(q, a, q1);
            /* Completing q leaves its low limb unchanged. d has one limb. */
            dq = vadd(dq, shift_up(vmul32(d, upper(q))));
            det = difference(product(p, q1), product(p1, q));
            norm = difference(product(p, p), product(dq, q));
        }

        store(out + i, p);
        store(out + stride + i, q);
        store(out + 2 * stride + i, det.lo);
        store(out + 3 * stride + i, det.hi);
        store(out + 4 * stride + i, norm.lo);
        store(out + 5 * stride + i, norm.hi);
    }
    if (i < n)
        scalar(n - i, stride, in + i, out + i);
}
