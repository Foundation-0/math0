/* High determinant closure. The input uses the border enumeration in
   border.c. Neighborhoods include the vertex itself. Determinants here
   are scaled by 4^(n-1), integral by subtracting one row from the rest. */
typedef __int128 wide;
typedef uint32_t mask;
enum { SLOTS = 131072, MAX_GRAPHS = 65536 };
struct graph {
    mask a[N];
    wide det;
    int link;
};
static struct graph queue[MAX_GRAPHS];
static int heads[SLOTS], queued, found;
static wide spectrum[SLOTS], cut, floor_det;
static mpz_t scale_tmp;
static FILE *square_file;

static wide scaled(mpz_srcptr x) {
    mpz_ptr t = scale_tmp;
    require(mpz_divisible_2exp_p(x, 2*(n-1)));
    mpz_tdiv_q_2exp(t, x, 2*(n-1));
    require(mpz_sizeinbase(t, 2) <= 90);
    wide a = 0;
    mpz_export(&a, NULL, 1, sizeof(a), 0, 0, t);
    return mpz_sgn(x) < 0 ? -a : a;
}

static mask bit(int x) {
    return UINT32_C(1) << x;
}

static int degree(mask x) {
    return __builtin_popcount(x);
}

/* Stop if even the least expensive k toggles hit the cutoff. Positive
   determinants of parents are <= n^n/4^(n-1) < 2^77. Each multiplier
   below is <2^31 for k <= n-2. */
static int last_toggle(wide D) {
    for (int t = 1; t <= n-2; ++t) {
        wide p = 16*t, q = n+3*(t-1), r = 4*(n*n-9);
        if (r*q*q*d*(D-cut) <= r*p*q*(D-floor_det) + p*p*d*D)
            return t-1;
    }
    return n-2;
}

/* A hash is only an index. Discard a state only after constructing an
   adjacency-preserving bijection. Equal closed neighborhoods identify
   interchangeable twins. */
static int same(const mask *a, const mask *z, int i, int *map, mask used) {
    if (i == n)
        return 1;
    for (int j = 0; j < n; ++j) {
        if ((used & bit(j)) || degree(a[i]) != degree(z[j]))
            continue;
        int l = 0;
        while (l < j && ((used & bit(l)) || z[j] != z[l]))
            ++l;
        if (l < j)
            continue;
        for (l = 0; l < i; ++l) {
            if (!!(a[i] & bit(l)) != !!(z[j] & bit(map[l])))
                break;
        }
        if (l == i) {
            map[i] = j;
            if (same(a, z, i+1, map, used | bit(j)))
                return 1;
        }
    }
    return 0;
}

static void retain(const mask *a, wide D) {
    if (D <= cut)
        return;
    uint64_t hsh = (uint64_t)D ^ (uint64_t)(D >> 64);
    hsh = (hsh ^ (hsh >> 31)) * UINT64_C(0x9e3779b97f4a7c15);
    unsigned key = (unsigned)(hsh >> 47), idx = key;
    while (spectrum[idx] && spectrum[idx] != D)
        idx = (idx+1) % SLOTS;
    if (!spectrum[idx]) {
        require(++found < SLOTS);
        spectrum[idx] = D;
    }
    /* Retain every reached square before isomorphism elimination.
       The graph file uses ordinary adjacency, without diagonal ones. */
    if (square_file) {
        mpz_import(scale_tmp, 1, 1, sizeof(D), 0, 0, &D);
        if (mpz_perfect_square_p(scale_tmp)) {
            fprintf(square_file, "%d ", n);
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    fputc(i != j && (a[i] & bit(j)) ? '1' : '0', square_file);
            fputc('\n', square_file);
            require(!ferror(square_file));
        }
    }
    if (!last_toggle(D))
        return;
    int map[N];
    for (int j = heads[key]; j >= 0; j = queue[j].link) {
        const struct graph *g = &queue[j];
        if (g->det == D && same(a, g->a, 0, map, 0))
            return;
    }
    require(queued < MAX_GRAPHS);
    struct graph *g = &queue[queued];
    memcpy(g->a, a, n*sizeof(mask));
    g->det = D;
    g->link = heads[key];
    heads[key] = queued++;
}

static void seed(const struct pattern *const *picked) {
    wide D = scaled(value);
    if (D <= cut)
        return;
    mask a[N] = {0};
    a[n-1] = bit(n-1);
    int pos = 0;
    for (int i = 0; i < k; ++i) {
        int r = size[i], sum = picked[i]->sum;
        int plus = (r+sum)/4;
        /* sum(x^2)=2*sum(x)+3r iff every entry is -1 or +3. */
        require(picked[i]->cost == b[i]*(2*sum+3*r)-4*sum*sum);
        mask group = (bit(r)-1) << pos;
        for (int j = 0; j < r; ++j, ++pos) {
            a[pos] = group;
            if (j < plus) {
                a[pos] |= bit(n-1);
                a[n-1] |= bit(pos);
            }
        }
    }
    retain(a, D);
}

static mpz_t matrix[N][2*N], original, aux, adj[N][N];
static int labels[N];

/* Let U indicate closed-neighborhood classes, W=U^t U and G=dI+UBU^t.
   For C=dI+BW we have det G=d^(n-m)det C and
   adj(G) = d^(n-m-1) (det C I - U adj(C) B U^t).
   Eliminate [C|B] fraction-free with positive principal pivots. */
static int adjugate(const struct graph *g) {
    int m = 0, rep[N], mult[N] = {0};
    for (int i = 0; i < n; ++i) {
        int j = 0;
        while (j < m && g->a[rep[j]] != g->a[i])
            ++j;
        if (j == m) rep[m++] = i;
        labels[i] = j;
        ++mult[j];
    }
    if (m == n)
        return 0;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            int z = g->a[rep[i]] & bit(rep[j]) ? 3 : -1;
            mpz_set_si(matrix[i][j], z*mult[j] + (i == j ? d : 0));
            mpz_set_si(matrix[i][m+j], z);
        }
    }
    mpz_set_ui(original, 1);
    for (int l = 0; l < m; ++l) {
        mpz_ptr pivot = matrix[l][l];
        require(mpz_sgn(pivot) > 0);
        for (int i = 0; i < m; ++i) {
            if (i == l)
                continue;
            for (int j = l+1; j < 2*m; ++j) {
                mpz_ptr z = matrix[i][j];
                mpz_mul(z, z, pivot);
                mpz_submul(z, matrix[i][l], matrix[l][j]);
                require(mpz_divisible_p(z, original));
                mpz_divexact(z, z, original);
            }
        }
        mpz_set(original, pivot);
    }
    mpz_ui_pow_ui(aux, d, n-m-1);
    for (int i = 0; i < n; ++i) {
        for (int j = i; j < n; ++j) {
            mpz_neg(adj[i][j], matrix[labels[i]][m+labels[j]]);
            if (i == j) mpz_add(adj[i][j], adj[i][j], original);
            mpz_mul(adj[i][j], adj[i][j], aux);
            if (j != i) mpz_set(adj[j][i], adj[i][j]);
        }
    }
    mpz_mul(original, original, aux);
    mpz_mul_ui(original, original, d);
    require(scaled(original) == g->det);
    return 1;
}

/* det(G+e_i delta^t+delta e_i^t) is quadratic in delta. Precompute
   its squarefree polynomial on the Boolean choices of individual toggles.
   Even before cancellation, a path adds <2^10 terms each bounded by 2^90. */
static wide coeff[N][N];
static void polynomial(const struct graph *g, int i) {
    int ready[N][N] = {{0}};
    wide cache[N][N];
    for (int j = 0; j < n; ++j) {
        if (j == i)
            continue;
        int x = g->a[i] & bit(j) ? -4 : 4;
        for (int l = j; l < n; ++l) {
            if (l == i)
                continue;
            int a = labels[j], z = labels[l];
            if (j != l && ready[a][z]) {
                coeff[j][l] = coeff[l][j] = cache[a][z];
                continue;
            }
            int y = g->a[i] & bit(l) ? -4 : 4;
            mpz_mul(aux, adj[i][j], adj[i][l]);
            mpz_submul(aux, adj[i][i], adj[j][l]);
            require(mpz_divisible_p(aux, original));
            mpz_divexact(aux, aux, original);
            mpz_mul_si(aux, aux, x*y*(1+(l != j)));
            if (l == j) {
                if (x < 0) mpz_submul_ui(aux, adj[i][j], 8);
                else mpz_addmul_ui(aux, adj[i][j], 8);
            }
            coeff[j][l] = coeff[l][j] = scaled(aux);
            if (j != l) {
                cache[a][z] = cache[z][a] = coeff[j][l];
                ready[a][z] = ready[z][a] = 1;
            }
        }
    }
}

static int order[N], twins[N];
static void toggle(const struct graph *g, int i, int start, mask changed,
                   int t, int max_t, wide D) {
    if (t && D > cut && D < g->det) {
        mask a[N];
        for (int j = 0; j < n; ++j)
            a[j] = g->a[j] ^ (j == i ? changed : changed & bit(j) ? bit(i) : 0);
        int ok = 1;
        for (int j = 0; j < n && ok; ++j)
            for (mask u = a[j] & (bit(j)-1); u; u &= u-1)
                if (degree(a[j] ^ a[__builtin_ctz(u)]) > t)
                    ok = 0;
        if (ok)
            retain(a, D);
    }
    if (t == max_t)
        return;
    for (int p = start; p < n-2; ++p) {
        if (p > start && twins[p])
            continue;
        int j = order[p];
        wide next = D + coeff[j][j];
        for (mask u = changed; u; u &= u-1)
            next += coeff[j][__builtin_ctz(u)];
        toggle(g, i, p+1, changed | bit(j), t+1, max_t, next);
    }
}

static void expand_graph(const struct graph *g) {
    int max_t = last_toggle(g->det);
    if (!adjugate(g))
        return;
    mask seen = 0;
    for (int i = 0; i < n; ++i) {
        if (seen & bit(i))
            continue;
        int partner = -1;
        for (int j = i+1; j < n; ++j) {
            if (g->a[i] == g->a[j]) {
                partner = j;
                seen |= bit(j);
            }
        }
        if (partner < 0)
            continue;
        polynomial(g, i);
        mask used = bit(i) | bit(partner);
        int l = 0;
        for (int j = 0; j < n; ++j) {
            if (used & bit(j))
                continue;
            for (int u = j; u < n; ++u) {
                if (!(used & bit(u)) && g->a[j] == g->a[u]) {
                    used |= bit(u);
                    order[l] = u;
                    twins[l++] = u != j;
                }
            }
        }
        require(l == n-2);
        toggle(g, i, 0, 0, 0, max_t, g->det);
    }
}

static void setup(void) {
    mpz_init2(scale_tmp, 256);
    const long targets[] = {320, 25515, 3411968, 698900000, 202300000000};
    wide base = targets[(n-11)/4];
    cut = base*base;
    floor_det = scaled(threshold);
    require(cut > floor_det);
    queued = found = 0;
    for (int j = 0; j < SLOTS; ++j) {
        heads[j] = -1;
        spectrum[j] = 0;
    }
}

static void closure(void) {
    /* A large entry in a nonborder would give a parent losing at least
       b=4+4(n-2)/(4n-9). Even the largest nonblock border fails that test. */
    wide D = scaled(border);
    wide q = 4*n-9, p = 4*q+4*(n-2), r = 4*(n*n-9);
    require(r*q*q*d*(D-cut) <= r*p*q*(D-floor_det) + p*p*d*D);
    mpz_inits(original, aux, NULL);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            mpz_init2(adj[i][j], 256);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < 2*n; ++j)
            mpz_init2(matrix[i][j], 512);
    for (int i = 0; i < queued; ++i)
        expand_graph(&queue[i]);
    for (int i = 0; i < SLOTS; ++i) {
        if (spectrum[i]) {
            mpz_import(aux, 1, 1, sizeof(wide), 0, 0, &spectrum[i]);
            mpz_mul_2exp(aux, aux, 2*(n-1));
            gmp_printf("%d %Zd\n", n, aux);
        }
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < 2*n; ++j)
            mpz_clear(matrix[i][j]);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            mpz_clear(adj[i][j]);
    mpz_clears(original, aux, scale_tmp, NULL);
}
