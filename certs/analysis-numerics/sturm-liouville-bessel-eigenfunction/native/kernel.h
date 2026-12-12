/* Instantiate for each lane type. Inputs are bounded by the fixed suite in
 * fixtures.h. This file intentionally has no include guard. */
static TARGET void FN(chain)(const Chain *c, Spectrum *s, enum fault fault)
{
    const V zero = broadcast(0);
    const V one = broadcast(1);
    for (int i = 0; i < BATCH; i += LANES) {
        V a = load(c->a + i), b = load(c->b + i);
        V older = zero, old = one, last = fault == BAD_COUNT ? sub(zero, one) : one;
        V count = zero, green = zero;
        V pl = load(c->p[0] + i);
        V ul = load(c->u[0] + i), vl = load(c->v[0] + i);
        V u = load(c->u[1] + i), v = load(c->v[1] + i);
        V left = narrow(pl, sub(narrow(ul, v), narrow(u, vl)));
        for (int k = 0; k < c->n; ++k) {
            V pr = load(c->p[k+1] + i);
            V diag = add(add(pl, pr), load(c->q[k] + i));
            V shift = narrow(a, load(c->w[k] + i));
            V edge = narrow(b, pl);
            V x = sub(narrow(b, diag), shift);
            V term = mul(narrow(edge, edge), older);
            V d = sub(mul(x, old), fault == BAD_MINOR ? zero : term);
            store(s->minor[k] + i, d);
            update(d, &last, &count);
            older = old;
            old = d;

            V ur = load(c->u[k+2] + i), vr = load(c->v[k+2] + i);
            V lu = sub(narrow(diag, u), add(narrow(pl, ul), narrow(pr, ur)));
            V lv = sub(narrow(diag, v), add(narrow(pl, vl), narrow(pr, vr)));
            green = add(green, sub(narrow(lu, v), narrow(u, lv)));
            pl = pr;
            ul = u;
            vl = v;
            u = ur;
            v = vr;
        }
        V right = narrow(pl, sub(narrow(ul, v), narrow(u, vl)));
        store(s->count + i, count);
        store(s->green + i, green);
        store(s->residual + i, sub(green, sub(right, fault == BAD_FLUX ? zero : left)));
    }
}

static TARGET void FN(sphere)(const Point *z, Pair *r, enum fault fault)
{
    const V zero = broadcast(0);
    const V one = broadcast(1);
    for (int i = 0; i < BATCH; i += LANES) {
        V a = load(z->a + i), b = load(z->b + i);
        V aa = fault == BAD_DERIVATIVE ? zero : narrow(a, a);
        V bb = narrow(b, b);
        /* Start at orders -1/2 and +1/2, with cos and sin respectively.
         * At step j, values have scale b^j and x-derivatives b^(j+1).
         * The first step uses b because cos has no denominator. */
        V prev_p = zero, prev_q = one, prev_dp = zero, prev_dq = zero;
        V p = one, q = zero, dp = zero, dq = zero;
        for (int j = 0; j < z->m; ++j) {
            V odd = broadcast(2*j + (fault == BAD_ORDER ? 0 : 1));
            V scale = j == 0 ? b : bb;
            V np = sub(narrow(odd, narrow(a, p)), narrow(scale, prev_p));
            V nq = sub(narrow(odd, narrow(a, q)), narrow(scale, prev_q));
            V ndp = sub(narrow(odd, sub(narrow(a, dp), narrow(aa, p))), narrow(bb, prev_dp));
            V ndq = sub(narrow(odd, sub(narrow(a, dq), narrow(aa, q))), narrow(bb, prev_dq));
            prev_p = p;
            prev_q = q;
            prev_dp = dp;
            prev_dq = dq;
            p = np;
            q = nq;
            dp = ndp;
            dq = ndq;
        }
        /* In (sin, cos) coordinates, the derivative maps (P,Q) to
         * (P'-Q,Q'+P). The negative-order solution is a signed rotation. */
        V w = sub(mul(sub(dp, narrow(b, q)), q), mul(add(dq, narrow(b, p)), p));
        if (((z->m & 1) != 0) != (fault == BAD_SIGN))
            w = sub(zero, w);
        store(r->p + i, p);
        store(r->q + i, q);
        store(r->dp + i, dp);
        store(r->dq + i, dq);
        store(r->w + i, w);
    }
}
#undef V
#undef TARGET
#undef FN
#undef LANES
#undef load
#undef store
#undef broadcast
#undef add
#undef sub
#undef mul
#undef narrow
#undef update
