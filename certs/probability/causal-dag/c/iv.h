#ifndef CAUSAL_CERT_IV_H
#define CAUSAL_CERT_IV_H

/* A latent type selects two deterministic binary functions. Rows of each
 * function table give the pair of outputs at inputs zero and one. */
static const int iv_response[4][2] = {{0, 0}, {1, 0}, {0, 1}, {1, 1}};

static bool iv_matches(int row, int type) {
    int z = row / 4;
    int x = iv_response[type / 4][z];
    int y = iv_response[type % 4][x];
    return 2 * x + y == row % 4;
}

static Q iv_prices(Reader *r, const Q b[8], Q dual[16]) {
    Q obj = qi(0);
    for (int t = 0; t < 16; ++t) dual[t] = qi(0);
    for (int row = 0; row < 8; ++row) {
        Q price = rat(r);
        obj = qadd(obj, qmul(b[row], price));
        for (int t = 0; t < 16; ++t)
            if (iv_matches(row, t)) dual[t] = qadd(dual[t], price);
    }
    return obj;
}

static Q iv_bound(Reader *r, const Q b[8], bool lower) {
    Q claim = rat(r), q[16], total = qi(0);
    for (int t = 0; t < 16; ++t) {
        q[t] = rat(r);
        require(qcmp(q[t], qi(0)) >= 0, "negative response mass");
        total = qadd(total, q[t]);
    }
    require(qeq(total, qi(1)), "response mass sum");
    for (int row = 0; row < 8; ++row) {
        Q generated = qi(0);
        for (int t = 0; t < 16; ++t)
            if (iv_matches(row, t)) generated = qadd(generated, q[t]);
        require(qeq(generated, b[row]), "IV conditional mismatch");
    }

    Q dual[16], risk[2] = {qi(0), qi(0)};
    Q price = iv_prices(r, b, dual);
    for (int t = 0; t < 16; ++t) {
        const int *y = iv_response[t % 4];
        for (int x = 0; x < 2; ++x)
            if (y[x]) risk[x] = qadd(risk[x], q[t]);
        int cmp = qcmp(dual[t], qi(y[1] - y[0]));
        require(lower ? cmp <= 0 : cmp >= 0, "IV dual infeasible");
    }
    Q ace = qsub(risk[1], risk[0]);
    require(qeq(ace, claim), "IV endpoint mismatch");
    require(qeq(ace, price), "IV duality gap");
    return ace;
}

static void verify_iv(const char *name, Reader *r) {
    Q b[8];
    for (int z = 0; z < 2; ++z) {
        Q sum = qi(0);
        for (int k = 0; k < 4; ++k) {
            Q cell = rat(r);
            require(qcmp(cell, qi(0)) >= 0, "negative IV probability");
            sum = qadd(sum, cell);
            b[z * 4 + k] = cell;
        }
        require(qeq(sum, qi(1)), "IV conditional mass");
    }
    if (strcmp(name, "partial") == 0 || strcmp(name, "positive") == 0 ||
        strcmp(name, "point") == 0) {
        Q low = iv_bound(r, b, true);
        Q high = iv_bound(r, b, false);
        if (strcmp(name, "partial") == 0)
            require(qcmp(low, qi(0)) < 0 && qcmp(high, qi(0)) > 0,
                    "IV ambiguous sign");
        else if (strcmp(name, "positive") == 0)
            require(qcmp(low, qi(0)) > 0 && qcmp(low, high) < 0,
                    "IV positive interval");
        else
            require(qeq(low, high), "IV point identification");
        return;
    }

    static const char *const violations[4] = {
        "falsify-00", "falsify-01", "falsify-10", "falsify-11"
    };
    int i = 0;
    while (i < 4 && strcmp(name, violations[i]) != 0) ++i;
    require(i < 4, "unknown IV example");
    int j = 4 + 2 * (i / 2) + (1 - i % 2);
    Q excess = rat(r);
    require(qcmp(excess, qi(0)) > 0 && qeq(qsub(qadd(b[i], b[j]), qi(1)), excess),
            "IV instrumental inequality");
    Q dual[16];
    Q pairing = iv_prices(r, b, dual);
    for (int t = 0; t < 16; ++t)
        require(qcmp(dual[t], qi(0)) >= 0, "IV Farkas column");
    require(qcmp(pairing, qi(0)) < 0, "IV Farkas pairing");
}

#endif
