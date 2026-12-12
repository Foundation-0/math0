/* Coalitions use one bit per player. The table has at most 32 entries. */
static void t_shapley(int n, const Q *worth, const Q *phi) {
    static const int fact[] = {1, 1, 2, 6, 24, 120};
    int subsets = 1 << n;
    for (int i = 0; i < n; ++i) {
        int a = 1 << i, dummy = 1, symmetric = subsets - 1;
        Q total = num(0);
        for (int s = 0; s < subsets; ++s) {
            if ((s & a) != 0) continue;
            int k = 0;
            for (int t = s; t; t &= t - 1) ++k;
            Q gain = sub(worth[s | a], worth[s]);
            /* k! orders of predecessors and (n-1-k)! of successors */
            total = add(total, mul(gain, num(fact[k] * fact[n - 1 - k])));
            if (cmp(gain, worth[a])) dummy = 0;
            for (int j = 0; j < i; ++j) {
                int b = 1 << j;
                if (!(s & b) && cmp(worth[s | a], worth[s | b])) symmetric &= ~b;
            }
        }
        check(cmp(total, mul(phi[i], num(fact[n]))) == 0, "Shapley marginal sum");
        if (dummy) check(cmp(phi[i], worth[a]) == 0, "dummy payoff");
        for (int j = 0; j < i; ++j)
            if (symmetric & (1 << j)) check(!cmp(phi[i], phi[j]), "symmetric players");
    }
}

/* Build each coalition's allocation once by adding its highest indexed member. */
static int t_core(int n, const Q *worth, const Q *x) {
    Q sum[32];
    sum[0] = num(0);
    int state = 2, full = (1 << n) - 1;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int rest = 0; rest < bit; ++rest) {
            int s = bit | rest;
            sum[s] = add(sum[rest], x[i]);
            if (s == full) {
                check(!cmp(sum[s], worth[s]), "efficiency");
            } else {
                int status = 1 + cmp(sum[s], worth[s]);
                if (status < state) state = status;
            }
        }
    }
    return state;
}

static void t_convex(int n, const Q *worth) {
    /* Increasing marginal contributions on elementary squares suffice. */
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j) {
            int a = 1 << i, b = 1 << j;
            for (int s = 0; s < (1 << n); ++s) {
                if (s & (a | b)) continue;
                Q before = sub(worth[s | a], worth[s]);
                Q after = sub(worth[s | a | b], worth[s | b]);
                check(cmp(before, after) <= 0, "convexity");
            }
        }
}

static void t_balanced(int n, const Q *worth) {
    int full = (1 << n) - 1;
    int size = integer(1, full - 1), last = 0;
    Q weight[32], value = num(0);
    for (int s = 0; s <= full; ++s) weight[s] = num(0);
    for (int k = 0; k < size; ++k) {
        last = integer(last + 1, full - 1);
        weight[last] = q();
        check(cmp(weight[last], num(0)) > 0, "balance weight");
        value = add(value, mul(worth[last], weight[last]));
    }
    /* Sum the upper half, then fold it onto the lower half. */
    for (int bit = 1 << (n - 1); bit; bit >>= 1) {
        Q cover = num(0);
        for (int s = 0; s < bit; ++s) {
            cover = add(cover, weight[s + bit]);
            weight[s] = add(weight[s], weight[s + bit]);
        }
        check(!cmp(cover, num(1)), "player cover");
    }
    check(!cmp(value, q()), "balance value");
    check(cmp(value, worth[full]) > 0, "strict obstruction");
}

static void t_game(void) {
    int n = integer(3, 5);
    Q worth[32], phi[5], x[5];
    for (int s = 0; s < (1 << n); ++s) worth[s] = q();
    check(!cmp(worth[0], num(0)), "empty coalition");
    for (int i = 0; i < n; ++i) phi[i] = q();
    t_shapley(n, worth, phi);
    check(t_core(n, worth, phi) == integer(0, 2), "Shapley core status");
    if (integer(0, 1)) t_convex(n, worth);
    if (integer(0, 1)) {
        t_balanced(n, worth);
    } else {
        for (int i = 0; i < n; ++i) x[i] = q();
        check(t_core(n, worth, x) >= 1, "core membership");
    }
}

static void t_rank(int *position) {
    int used = 0;
    for (int k = 0; k < 3; ++k) {
        int x = integer(0, 2);
        check(!(used & (1 << x)), "repeated alternative");
        used |= 1 << x;
        position[x] = k;
    }
}

static void t_cycle(void) {
    int edge[3] = {0}, rank[3];
    for (int i = 0; i < 3; ++i) {
        t_rank(rank);
        for (int a = 0; a < 3; ++a)
            edge[a] += rank[a] < rank[(a + 1) % 3] ? 1 : -1;
    }
    for (int a = 0; a < 3; ++a)
        check(edge[a] == integer(1, 3), "Condorcet margin");
}

static void t_borda(void) {
    int x = integer(0, 2);
    int y = integer(0, 2);
    check(x != y, "Borda pair");
    int individual[2] = {0}, social[2];
    for (int k = 0; k < 2; ++k) {
        int positions[3], sum[3] = {0};
        for (int i = 0; i < 2; ++i) {
            t_rank(positions);
            if (positions[x] < positions[y]) individual[k] |= 1 << i;
            for (int a = 0; a < 3; ++a) sum[a] += positions[a];
        }
        t_rank(positions);
        for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
                if (positions[a] < positions[b]) check(sum[a] < sum[b], "Borda order");
        social[k] = positions[x] < positions[y];
    }
    check(individual[0] == individual[1], "changed votes");
    check(social[0] != social[1], "unchanged decision");
}

static void t_arrow(void) {
    /* Positions for orders ABC, ACB, BAC, BCA, CAB, CBA. */
    static const int pos[6][3] = {
        {0,1,2}, {0,2,1}, {1,0,2}, {2,0,1}, {1,2,0}, {2,1,0}
    };
    int n = integer(2, 3);
    int profiles = n == 2 ? 36 : 216;
    int full = (1 << n) - 1, base = 1 << (full - 1);
    int rules = base * base * base;
    int edges[216][3] = {{0}};
    for (int p = 0; p < profiles; ++p) {
        int digits = p;
        for (int i = n - 1; i >= 0; --i) {
            const int *voter = pos[digits % 6];
            digits /= 6;
            for (int j = 0; j < 3; ++j)
                if (voter[j] < voter[(j + 1) % 3]) edges[p][j] |= 1 << i;
        }
    }
    /* Lift each interior truth table to include the two unanimous masks. */
    int dictators[3] = {0}, hist[217] = {0}, accepted = 0, seen = 0;
    for (int code = 0; code < rules; ++code) {
        int ab = (code / base / base) * 2 + (1 << full);
        int bc = (code / base % base) * 2 + (1 << full);
        int ca = (code % base) * 2 + (1 << full);
        int first = 0;
        for (int p = 0; p < profiles; ++p) {
            int a = (ab >> edges[p][0]) & 1;
            int b = (bc >> edges[p][1]) & 1;
            int c = (ca >> edges[p][2]) & 1;
            if (a == b && b == c) {
                first = p + 1;
                break;
            }
        }
        if (n == 2) check(first == integer(0, 36), "cycle index");
        ++hist[first];
        if (first) continue;
        int matches = full;
        for (int p = 0; p < profiles; ++p) {
            int out[3] = {ab, bc, ca};
            for (int j = 0; j < 3; ++j) {
                int yes = edges[p][j];
                matches &= ((out[j] >> yes) & 1) ? yes : (full ^ yes);
            }
        }
        check(matches && !(matches & (matches - 1)) && !(seen & matches), "unique dictator");
        seen |= matches;
        check(accepted < n, "too many Arrow survivors");
        dictators[accepted++] = code;
    }
    check(seen == full && accepted == n, "missing dictatorship");
    if (n == 3)
        for (int i = 0; i <= profiles; ++i)
            check(hist[i] == integer(0, rules), "cycle count");
    for (int i = 0; i < n; ++i)
        check(dictators[i] == integer(0, rules - 1), "dictator index");
}

static void coalitions(const char *kind) {
    if (IS("tu")) t_game();
    else if (IS("arrow")) t_arrow();
    else if (IS("condorcet")) t_cycle();
    else if (IS("iia")) t_borda();
    else check(0, "unknown social choice kind");
}
