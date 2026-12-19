/* Permutations of F_5, indexed with the identity first. */
typedef struct {
    uint8_t mul[120][120], inv[120];
} dg_table;

typedef struct {
    int size;
    uint8_t list[120], seen[120];
} dg_set;

static void dg_add(dg_set *s, int x)
{
    if (!s->seen[x]) {
        s->seen[x] = 1;
        s->list[s->size++] = (uint8_t)x;
    }
}

static dg_set dg_derived(const dg_table *g, const dg_set *s)
{
    dg_set h = {0};
    dg_add(&h, 0);
    for (int i = 0; i < s->size; ++i) {
        for (int j = 0; j < s->size; ++j) {
            int a = s->list[i], b = s->list[j];
            /* (ba)^-1 (ab) = a^-1 b^-1 a b */
            dg_add(&h, g->mul[g->inv[g->mul[b][a]]][g->mul[a][b]]);
        }
    }
    /* Extend the queue by products with each original commutator.
       In a finite group, positive powers already include inverses. */
    int generators = h.size;
    for (int i = 0; i < h.size; ++i)
        for (int j = 0; j < generators; ++j)
            dg_add(&h, g->mul[h.list[i]][h.list[j]]);
    return h;
}

static int derived_solvable(const char *name)
{
    int order = !strcmp(name, "S5") ? 120 : !strcmp(name, "A5") ? 60 :
                !strcmp(name, "F20") ? 20 : !strcmp(name, "D5") ? 10 :
                !strcmp(name, "C5") ? 5 : 0;
    require(order != 0, "unknown quintic group");
    int perm[120][5];
    uint8_t index[3125] = {0};  /* base-five code -> one-based permutation index */
    dg_set s = {0};
    for (int code = 0; code < 3125; ++code) {
        int x[5], mask = 0, inversions = 0, v = code;
        for (int i = 4; i >= 0; --i) {
            x[i] = v % 5;
            v /= 5;
            mask |= 1 << x[i];
            for (int j = i + 1; j < 5; ++j)
                inversions += x[i] > x[j];
        }
        if (mask != 31 || (order == 60 && inversions % 2))
            continue;
        if (order <= 20) {
            /* Translations, translations with inversion, or all affine maps. */
            int a = (x[1] - x[0] + 5) % 5;
            int allowed = order == 20 || a == 1 || (order == 10 && a == 4);
            for (int i = 2; i < 5; ++i)
                allowed &= x[i] == (a * i + x[0]) % 5;
            if (!allowed)
                continue;
        }
        index[code] = (uint8_t)(s.size + 1);
        memcpy(perm[s.size], x, sizeof x);
        dg_add(&s, s.size);
    }
    require(s.size == order, "quintic group order");
    dg_table g;
    for (int i = 0; i < order; ++i) {
        int inv = -1;
        for (int j = 0; j < order; ++j) {
            int code = 0;
            for (int k = 0; k < 5; ++k)
                code = 5 * code + perm[i][perm[j][k]];
            require(index[code] != 0, "group closure");
            g.mul[i][j] = (uint8_t)(index[code] - 1);
            if (g.mul[i][j] == 0)
                inv = j;
        }
        require(inv >= 0, "group inverse");
        g.inv[i] = (uint8_t)inv;
    }
    while (s.size > 1) {
        dg_set h = dg_derived(&g, &s);
        int expected = s.size >= 60 ? 60 : s.size == 5 ? 1 : 5;
        require(h.size == expected, "derived subgroup order");
        if (h.size == s.size)
            break;
        s = h;
    }
    require(s.size == (order >= 60 ? 60 : 1), "terminal derived subgroup");
    return s.size == 1;
}
