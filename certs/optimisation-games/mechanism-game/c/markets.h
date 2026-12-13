/* Auctions with four bidders. Base-five digits name owners, zero means unsold. */
static int m_mask(int a, int i) {
    int s = 0;
    for (int bit = 4; bit; bit /= 2, a /= 5)
        if (a % 5 == i + 1) s |= bit;
    return s;
}

static Q m_others(Q table[4][8], int a, int i) {
    Q total = num(0);
    for (int j = 0; j < 4; ++j)
        if (i != j) total = add(total, table[j][m_mask(a, j)]);
    return total;
}

/* Replace bidder i's row by bid, or exclude i when bid is null. */
static int m_choose(Q table[4][8], int i, Q *bid, Q *total) {
    int winner = 0;
    *total = num(0);
    for (int a = 0; a < 125; ++a) {
        int s = m_mask(a, i);
        if (!bid && s != 0) continue;
        Q value = m_others(table, a, i);
        if (bid) value = add(value, bid[s]);
        if (cmp(value, *total) > 0) {
            *total = value;
            winner = a;
        }
    }
    return winner;
}

static void m_read_row(Q *v) {
    for (int s = 0; s < 8; ++s) {
        v[s] = q();
        for (int t = 0; t < s; ++t)
            if ((s & t) == t) check(cmp(v[s], v[t]) >= 0, "free disposal");
    }
    check(cmp(v[0], num(0)) == 0, "empty bundle");
}

static int m_same(Q *a, Q *b) {
    for (int s = 0; s < 8; ++s)
        if (cmp(a[s], b[s])) return 0;
    return 1;
}

static void m_vcg(Q table[4][8], int win, int i) {
    Q outside;
    m_choose(table, i, NULL, &outside);
    Q payment = sub(outside, m_others(table, win, i));
    Q u = sub(table[i][m_mask(win, i)], payment);
    check(cmp(q(), outside) == 0, "welfare without bidder");
    check(cmp(q(), payment) == 0, "pivot payment");
    check(cmp(payment, num(0)) >= 0 && cmp(u, num(0)) >= 0, "transfer or participation");

    const int factors[] = {0, 4, 7, 9, 16};
    Q grid[19][8];
    for (int k = 0; k < 19; ++k) {
        Q *bid = grid[k];
        for (int s = 0; s < 8; ++s) {
            if (k < 5) {
                bid[s] = mul(table[i][s], divq(num(factors[k]), num(8)));
            } else {
                int target = (k - 3) / 2;
                Q price = (k % 2) ? divq(table[i][7], num(2)) : mul(table[i][7], num(2));
                bid[s] = (s & target) == target ? price : num(0);
            }
        }
        check(!m_same(bid, table[i]), "truth in grid");
        for (int t = 0; t < k; ++t)
            check(!m_same(bid, grid[t]), "duplicate report");
        Q reported;
        int alt = m_choose(table, i, bid, &reported);
        Q price = sub(outside, sub(reported, bid[m_mask(alt, i)]));
        check(integer(0, 124) == alt, "misreport outcome");
        check(cmp(q(), price) == 0, "misreport price");
        Q deviation = sub(table[i][m_mask(alt, i)], price);
        check(cmp(u, deviation) >= 0, "DSIC");
    }
}

static void m_auction(int paybid) {
    Q table[4][8], best;
    for (int i = 0; i < 4; ++i) m_read_row(table[i]);
    int win = m_choose(table, 0, table[0], &best);
    check(integer(0, 124) == win, "allocation");
    check(cmp(q(), best) == 0, "welfare");
    if (paybid) {
        int i = integer(0, 3);
        Q bid[8];
        m_read_row(bid);
        for (int s = 0; s < 8; ++s)
            check(cmp(bid[s], table[i][s]) <= 0, "overbid");
        int alt = m_choose(table, i, bid, &best);
        int bundle = m_mask(alt, i);
        Q gain = sub(table[i][bundle], bid[bundle]);
        check(integer(0, 124) == alt, "pay-bid outcome");
        check(cmp(q(), gain) == 0 && cmp(gain, num(0)) > 0, "shading gain");
    } else {
        for (int i = 0; i < 4; ++i) m_vcg(table, win, i);
    }
}

static void m_myerson(void) {
    int n = integer(2, 32);
    Q bid = q();
    Q rent = q();
    Q second = q();
    Q slope = q();
    Q total = q();
    check(cmp(rent, divq(num(1), num(n))) == 0, "allocation integral");
    check(cmp(second, divq(num(n - 1), num(n))) == 0, "second price");
    check(cmp(bid, second) == 0 && cmp(add(bid, rent), num(1)) == 0, "payment");
    check(cmp(slope, num(n - 1)) == 0 && cmp(mul(num(n), bid), slope) == 0,
          "utility derivative");
    check(cmp(total, mul(divq(num(n), num(n + 1)), second)) == 0, "expected revenue");
}

/* Each matching maps men to women. Smaller ranks are preferred. */
typedef struct {
    int n;
    int men[8][8], rm[8][8], rw[8][8];
} MMarket;

static void m_order(int n, int *order, int *rank) {
    int used = 0;
    for (int k = 0; k < n; ++k) {
        int i = integer(0, n - 1);
        check(!(used & (1 << i)), "duplicate partner");
        used |= 1 << i;
        if (order) order[k] = i;
        if (rank) rank[i] = k;
    }
}

static int m_inverse(int n, const int *p, int j) {
    for (int i = 0; i < n; ++i)
        if (p[i] == j) return i;
    check(0, "incomplete matching");
    return 0;
}

static void m_da(const MMarket *w, const int *goal) {
    int next[8] = {0}, held[8];
    for (int j = 0; j < w->n; ++j) held[j] = -1;
    for (int k = 0; k < w->n; ++k) {
        int i = k;
        while (i != -1) {
            check(next[i] < w->n, "proposal list exhausted");
            int j = w->men[i][next[i]++];
            int old = held[j];
            if (old == -1 || w->rw[j][i] < w->rw[j][old]) {
                held[j] = i;
                i = old;
            }
        }
    }
    for (int i = 0; i < w->n; ++i)
        check(held[goal[i]] == i, "deferred acceptance");
}

static int m_stable(const MMarket *w, const int *p) {
    for (int i = 0; i < w->n; ++i) {
        for (int k = 0; k < w->n; ++k) {
            int j = p[k];
            if (w->rm[i][j] < w->rm[i][p[i]] && w->rw[j][i] < w->rw[j][k])
                return 0;
        }
    }
    return 1;
}

/* Count every stable bijection. When supplied, test the proposed men-optimum
   against every stable alternative, including the proposed optimum itself. */
static int m_count(const MMarket *w, const int *goal, int *p, int i, int used) {
    if (i == w->n) {
        if (!m_stable(w, p)) return 0;
        if (goal)
            for (int k = 0; k < w->n; ++k)
                check(w->rm[k][goal[k]] <= w->rm[k][p[k]], "men-optimality");
        return 1;
    }
    int count = 0;
    for (int j = 0; j < w->n; ++j)
        if (!(used & (1 << j))) {
            p[i] = j;
            count += m_count(w, goal, p, i + 1, used | (1 << j));
        }
    return count;
}

static void m_matching(int roth) {
    MMarket w = {0};
    int n = w.n = integer(3, 8);
    check(roth ? n == 3 : (n == 6 || n == 8), "market size");
    for (int i = 0; i < n; ++i) m_order(n, w.men[i], w.rm[i]);
    for (int j = 0; j < n; ++j) m_order(n, NULL, w.rw[j]);
    int a[8], b[8], p[8];
    m_order(n, a, NULL);
    m_order(n, b, NULL);
    m_da(&w, a);
    check(memcmp(a, b, sizeof(int) * n) != 0, "same outcome");
    check(m_stable(&w, a) && m_stable(&w, b), "blocking pair");
    check(m_count(&w, a, p, 0, 0) == 2, "stable set");

    MMarket altered = w;
    int j = integer(0, n - 1);
    m_order(n, NULL, altered.rw[j]);
    check(w.rw[j][m_inverse(n, b, j)] < w.rw[j][m_inverse(n, a, j)], "woman improves");
    m_da(&altered, b);
    check(m_stable(&altered, b) && m_count(&altered, NULL, p, 0, 0) == 1,
          "woman forces unique outcome");

    altered = w;
    int i = integer(0, n - 1);
    m_order(n, altered.men[i], altered.rm[i]);
    check(w.rm[i][a[i]] < w.rm[i][b[i]], "man improves");
    check(m_stable(&altered, a) && m_count(&altered, NULL, p, 0, 0) == 1,
          "man forces unique outcome");
}

static void markets(const char *kind) {
    if (IS("vcg") || IS("paybid")) m_auction(IS("paybid"));
    else if (IS("myerson")) m_myerson();
    else m_matching(IS("roth"));
}
