/* Binary structural mechanisms. Node i occupies bit i of a full assignment. */
enum { SCM_NODES = 6, SCM_ROWS = 4 };

typedef struct {
    int n;
    unsigned parents[SCM_NODES];
    Q success[SCM_NODES][SCM_ROWS];
} Scm;

typedef struct {
    unsigned size;
    Q p[1u << SCM_NODES];
} ScmLaw;

/* Pack only the parents' bits, keeping the lowest-index parent first. */
static unsigned scm_row(unsigned parents, unsigned assignment) {
    unsigned index = 0, place = 1;
    while (parents) {
        if (parents & 1u) {
            if (assignment & 1u) index |= place;
            place <<= 1;
        }
        assignment >>= 1;
        parents >>= 1;
    }
    return index;
}

/* Split each prefix mass in topological order. A fixed node bypasses its
   mechanism entirely, so this also computes the truncated factorization. */
static void scm_run(const Scm *s, ScmLaw *law, unsigned fixed, unsigned values) {
    require(!(values & ~fixed), "invalid intervention");
    law->p[0] = qi(1);
    law->size = 1;
    for (int i = 0; i < s->n; ++i) {
        unsigned bit = 1u << i;
        for (unsigned a = 0; a < bit; ++a) {
            Q yes = (fixed & bit) ? qi(!!(values & bit))
                                  : s->success[i][scm_row(s->parents[i], a)];
            law->p[a | bit] = qmul(law->p[a], yes);
            law->p[a] = qsub(law->p[a], law->p[a | bit]);
        }
        law->size *= 2;
    }
    Q sum = qi(0);
    for (unsigned a = 0; a < law->size; ++a) {
        require(qcmp(law->p[a], qi(0)) >= 0, "negative joint mass");
        sum = qadd(sum, law->p[a]);
    }
    require(qeq(sum, qi(1)), "SCM normalization");
}

static Q scm_mass(const ScmLaw *law, unsigned mask, unsigned bits) {
    Q sum = qi(0);
    for (unsigned a = 0; a < law->size; ++a) {
        if ((a & mask) == bits) sum = qadd(sum, law->p[a]);
    }
    return sum;
}

/* P(event = value | given = bits), with disjoint event and evidence masks. */
static Q scm_cond(const ScmLaw *law, unsigned event, unsigned value,
                  unsigned given, unsigned bits) {
    require(!(event & given), "SCM event overlaps evidence");
    Q d = scm_mass(law, given, bits);
    require(qcmp(d, qi(0)) > 0, "null conditioning event");
    return qdiv(scm_mass(law, event | given, value | bits), d);
}

static void scm_claim(Reader *r, Q actual) {
    require(qeq(rat(r), actual), "SCM value mismatch");
}

/* bar deletes arrows into a set, under deletes arrows leaving a set. */
static bool scm_sep(const Scm *s, unsigned bar, unsigned under,
                    unsigned x, unsigned y, unsigned given) {
    unsigned cut[SCM_NODES];
    for (int i = 0; i < s->n; ++i) {
        cut[i] = (bar & (1u << i)) ? 0 : (s->parents[i] & ~under);
    }
    return separated(s->n, cut, x, y, given);
}

/* With IDs in topological order a single pass finds all directed descendants. */
static unsigned scm_reach(const Scm *s, unsigned from, unsigned blocked) {
    unsigned seen = from;
    for (int i = 0; i < s->n; ++i) {
        unsigned bit = 1u << i;
        if (!(bit & blocked) && (s->parents[i] & seen)) seen |= bit;
    }
    return seen & ~from;
}

static bool scm_backdoor(const Scm *s, unsigned x, unsigned y, unsigned adjust) {
    return !(scm_reach(s, x, 0) & adjust) && scm_sep(s, 0, x, x, y, adjust);
}

static void scm_triple(const Scm *s, const ScmLaw *law, Reader *r,
                       unsigned x, unsigned y, unsigned z, bool collider) {
    require(scm_sep(s, 0, 0, x, y, 0) == collider, "triple marginal graph");
    require(scm_sep(s, 0, 0, x, y, z) != collider, "triple conditional graph");
    for (int k = 0; k < 3; ++k) {
        unsigned given = k ? z : 0;
        unsigned bits = k == 2 ? z : 0;
        bool ci = true;
        Q delta = qi(0);
        for (unsigned i = 0; i < 2; ++i) {
            for (unsigned j = 0; j < 2; ++j) {
                Q joint = scm_cond(law, x | y, i*x | j*y, given, bits);
                Q px = scm_cond(law, x, i*x, given, bits);
                Q py = scm_cond(law, y, j*y, given, bits);
                Q residual = qsub(joint, qmul(px, py));
                if (!qeq(residual, qi(0))) ci = false;
                if (i && j) delta = residual;
            }
        }
        scm_claim(r, delta);
        if (collider ? k == 0 : k != 0) {
            require(ci, "Markov independence failure");
        } else if (!collider || k == 2) {
            require(!qeq(delta, qi(0)), "missing strict dependence");
        }
    }
}

/* Standardization over a binary covariate with its observational weights. */
static Q scm_adjust(const ScmLaw *law, unsigned x, unsigned value, unsigned y, unsigned z) {
    Q result = qi(0);
    for (unsigned i = 0; i < 2; ++i) {
        Q risk = scm_cond(law, y, y, x | z, value | i*z);
        result = qadd(result, qmul(risk, scm_mass(law, z, i*z)));
    }
    return result;
}

static void scm_simpson(const Scm *s, const ScmLaw *law, Reader *r) {
    enum { Z = 1, X = 2, Y = 4 };
    require(!scm_backdoor(s, X, Y, 0), "Simpson unblocked back-door path");
    require(scm_backdoor(s, X, Y, Z), "invalid Simpson adjustment");
    Q crude = qsub(scm_cond(law, Y, Y, X, X), scm_cond(law, Y, Y, X, 0));
    scm_claim(r, crude);
    require(qcmp(crude, qi(0)) < 0, "Simpson crude effect");
    Q weighted = qi(0);
    for (unsigned z = 0; z < 2; ++z) {
        Q treated = scm_cond(law, Y, Y, X | Z, X | z*Z);
        Q control = scm_cond(law, Y, Y, X | Z, z*Z);
        Q difference = qsub(treated, control);
        scm_claim(r, difference);
        require(qcmp(difference, qi(0)) > 0, "Simpson within-stratum effect");
        weighted = qadd(weighted, qmul(scm_mass(law, Z, z*Z), difference));
    }
    Q risk[2];
    for (unsigned x = 0; x < 2; ++x) {
        ScmLaw action;
        scm_run(s, &action, X, x*X);
        Q adjusted = scm_adjust(law, X, x*X, Y, Z);
        risk[x] = scm_mass(&action, Y, Y);
        scm_claim(r, adjusted);
        scm_claim(r, risk[x]);
        require(qeq(adjusted, risk[x]), "Simpson adjustment mismatch");
    }
    require(qeq(weighted, qsub(risk[1], risk[0])) && qcmp(weighted, qi(0)) > 0,
            "Simpson causal effect");
}

static void scm_mbias(const Scm *s, const ScmLaw *law, Reader *r) {
    enum { X = 4, M = 8, Y = 16 };
    require(scm_backdoor(s, X, Y, 0), "M-bias empty adjustment");
    require(!(scm_reach(s, X, 0) & M), "post-treatment M");
    require(!scm_backdoor(s, X, Y, M), "M must open the collider path");
    for (unsigned x = 0; x < 2; ++x) {
        ScmLaw action;
        scm_run(s, &action, X, x*X);
        Q observed = scm_cond(law, Y, Y, X, x*X);
        Q adjusted = scm_adjust(law, X, x*X, Y, M);
        Q truth = scm_mass(&action, Y, Y);
        scm_claim(r, observed);
        scm_claim(r, adjusted);
        scm_claim(r, truth);
        require(qeq(observed, truth), "M-bias unadjusted risk");
        if (x == 1) require(!qeq(adjusted, truth), "missing M-bias");
    }
}

static void scm_front(const Scm *s, const ScmLaw *law, Reader *r) {
    enum { X = 2, M = 4, Y = 8 };
    require((scm_reach(s, X, 0) & Y) && !(scm_reach(s, X, M) & Y),
            "front-door directed interception");
    require(!scm_backdoor(s, X, Y, 0), "front-door confounder");
    require(scm_backdoor(s, X, M, 0), "front-door X to M (rule 2)");
    require(scm_backdoor(s, M, Y, X), "front-door M to Y (rule 2)");
    require(scm_sep(s, X, 0, Y, X, M), "front-door rule 1");
    require(scm_sep(s, X, M, Y, M, X), "front-door exchange M (rule 2)");
    require(scm_sep(s, X | M, 0, Y, X, M), "front-door remove X (rule 3)");
    require(scm_sep(s, M, 0, X, M, 0), "front-door remove M (rule 3)");

    Q inner[2];
    for (unsigned m = 0; m < 2; ++m) {
        ScmLaw set_m;
        scm_run(s, &set_m, M, m*M);
        inner[m] = scm_adjust(law, M, m*M, Y, X);
        for (unsigned x = 0; x < 2; ++x) {
            require(qeq(scm_mass(&set_m, X, x*X), scm_mass(law, X, x*X)),
                    "do(M) changed P(X)");
            require(qeq(scm_cond(&set_m, Y, Y, X, x*X),
                        scm_cond(law, Y, Y, M | X, m*M | x*X)),
                    "M exchange conditional on X");
        }
        require(qeq(inner[m], scm_mass(&set_m, Y, Y)), "front-door inner sum");
        scm_claim(r, inner[m]);
    }
    for (unsigned x = 0; x < 2; ++x) {
        ScmLaw set_x;
        scm_run(s, &set_x, X, x*X);
        Q outer = qi(0);
        for (unsigned m = 0; m < 2; ++m) {
            ScmLaw both;
            scm_run(s, &both, M | X, m*M | x*X);
            Q weight = scm_cond(law, M, m*M, X, x*X);
            require(qeq(weight, scm_mass(&set_x, M, m*M)), "front-door X exchange");
            Q risk = scm_mass(&both, Y, Y);
            Q conditional = scm_cond(&set_x, Y, Y, M, m*M);
            require(qeq(conditional, scm_cond(&set_x, Y, Y, X | M, x*X | m*M)),
                    "front-door X insertion");
            require(qeq(conditional, risk), "front-door M exchange");
            require(qeq(risk, inner[m]), "front-door X deletion");
            outer = qadd(outer, qmul(weight, inner[m]));
        }
        Q observed = scm_cond(law, Y, Y, X, x*X);
        Q truth = scm_mass(&set_x, Y, Y);
        scm_claim(r, observed);
        scm_claim(r, outer);
        scm_claim(r, truth);
        require(qeq(outer, truth), "front-door residual");
        Q gap = qsub(observed, truth);
        require(qcmp(gap, qdiv(qi(1), qi(10))) > 0 ||
                qcmp(gap, qdiv(qi(-1), qi(10))) < 0, "weak front-door confounding");
    }
}

static void scm_napkin(const Scm *s, const ScmLaw *law, Reader *r) {
    enum { W = 4, Z = 8, X = 16, Y = 32 };
    require(scm_backdoor(s, Z, X | Y, W), "napkin adjustment for do(Z)");
    require(scm_sep(s, Z, X, Y, X, Z), "napkin X exchange under do(Z)");
    require(scm_sep(s, X | Z, 0, Y, Z, X), "napkin Z deletion under do(X)");
    for (unsigned x = 0; x < 2; ++x) {
        ScmLaw set_x;
        scm_run(s, &set_x, X, x*X);
        Q observed = scm_cond(law, Y, Y, X, x*X);
        Q truth = scm_mass(&set_x, Y, Y);
        scm_claim(r, observed);
        scm_claim(r, truth);
        require(!qeq(observed, truth), "napkin naive risk is exact");
        for (unsigned z = 0; z < 2; ++z) {
            ScmLaw set_z, both;
            scm_run(s, &set_z, Z, z*Z);
            scm_run(s, &both, X | Z, x*X | z*Z);
            Q num = qi(0), den = qi(0);
            for (unsigned w = 0; w < 2; ++w) {
                Q weight = scm_mass(law, W, w*W);
                unsigned evidence = z*Z | w*W;
                Q joint = scm_cond(law, X | Y, x*X | Y, Z | W, evidence);
                Q marginal = scm_cond(law, X, x*X, Z | W, evidence);
                num = qadd(num, qmul(weight, joint));
                den = qadd(den, qmul(weight, marginal));
            }
            scm_claim(r, num);
            scm_claim(r, den);
            require(qeq(num, scm_mass(&set_z, X | Y, x*X | Y)), "napkin numerator");
            require(qeq(den, scm_mass(&set_z, X, x*X)), "napkin denominator");
            require(qcmp(den, qi(0)) > 0, "napkin missing support");
            require(qeq(qdiv(num, den), scm_mass(&both, Y, Y)), "napkin X exchange");
            require(qeq(scm_mass(&both, Y, Y), truth), "napkin Z deletion");
        }
    }
}

static void verify_scm(const char *name, Reader *r) {
    enum { CHAIN, FORK, COLLIDER, DESCENDANT, SIMPSON, MBIAS, FRONT, NAPKIN, N_SCM };
    static const struct {
        const char *name;
        int n;
        unsigned parents[SCM_NODES];
    } cases[N_SCM] = {
        [CHAIN]      = {"chain",      3, {0, 1, 2}},
        [FORK]       = {"fork",       3, {0, 1, 1}},
        [COLLIDER]   = {"collider",   3, {0, 0, 3}},
        [DESCENDANT] = {"descendant", 4, {0, 0, 3, 4}},
        [SIMPSON]    = {"simpson",    3, {0, 1, 3}},
        [MBIAS]      = {"mbias",      5, {0, 0, 1, 3, 6}},
        [FRONT]      = {"front",      4, {0, 1, 2, 5}},
        [NAPKIN]     = {"napkin",     6, {0, 0, 3, 4, 9, 18}},
    };
    int kind = 0;
    while (kind < N_SCM && strcmp(name, cases[kind].name)) ++kind;
    require(kind < N_SCM, "unknown SCM case");
    Scm s = {0};
    s.n = number(r, SCM_NODES);
    require(s.n == cases[kind].n, "SCM size mismatch");
    for (int i = 0; i < s.n; ++i) {
        s.parents[i] = number(r, (1 << i) - 1);
        require(s.parents[i] == cases[kind].parents[i], "SCM parent mismatch");
    }
    for (int i = 0; i < s.n; ++i) {
        unsigned rows = scm_row(s.parents[i], s.parents[i]) + 1;
        require(rows <= SCM_ROWS, "SCM table size");
        for (unsigned j = 0; j < rows; ++j) {
            Q p = rat(r);
            require(qcmp(p, qi(0)) > 0 && qcmp(p, qi(1)) < 0, "SCM strict positivity");
            s.success[i][j] = p;
        }
    }
    ScmLaw law;
    scm_run(&s, &law, 0, 0);
    for (unsigned a = 0; a < law.size; ++a) scm_claim(r, law.p[a]);
    switch (kind) {
        case CHAIN:      scm_triple(&s, &law, r, 1, 4, 2, false); break;
        case FORK:       scm_triple(&s, &law, r, 2, 4, 1, false); break;
        case COLLIDER:   scm_triple(&s, &law, r, 1, 2, 4, true); break;
        case DESCENDANT: scm_triple(&s, &law, r, 1, 2, 8, true); break;
        case SIMPSON:    scm_simpson(&s, &law, r); break;
        case MBIAS:      scm_mbias(&s, &law, r); break;
        case FRONT:      scm_front(&s, &law, r); break;
        case NAPKIN:     scm_napkin(&s, &law, r); break;
    }
}
