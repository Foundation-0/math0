/* State-space checks. The including translation unit supplies checked Q
 * arithmetic, token readers and the error handler. */
#ifndef CONTROL_CERT_STATE_H
#define CONTROL_CERT_STATE_H

enum { ST_N = 5, ST_WIDTH = ST_N * ST_N };

typedef struct {
    int rows, cols;
    Q v[ST_N][ST_N];
} StMat;

/* Wide enough for either [B AB ... A^(n-1)B] or [U | V]. */
typedef struct {
    Q v[ST_N][ST_WIDTH];
} StRows;

static StMat st_read(int rows, int cols)
{
    StMat a = {.rows = rows, .cols = cols};
    for (int i = 0; i < rows; ++i)
        for (int j = 0; j < cols; ++j)
            a.v[i][j] = read_q();
    return a;
}

static StMat st_scalar(int n, Q d)
{
    StMat a = {.rows = n, .cols = n};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            a.v[i][j] = i == j ? d : qi(0);
    return a;
}

static StMat st_trans(StMat a)
{
    StMat b = {.rows = a.cols, .cols = a.rows};
    for (int i = 0; i < a.rows; ++i)
        for (int j = 0; j < a.cols; ++j)
            b.v[j][i] = a.v[i][j];
    return b;
}

static void st_same_shape(StMat a, StMat b)
{
    require(a.rows == b.rows && a.cols == b.cols, "matrix size mismatch");
}

static int st_equal(StMat a, StMat b)
{
    st_same_shape(a, b);
    for (int i = 0; i < a.rows; ++i)
        for (int j = 0; j < a.cols; ++j)
            if (!eq(a.v[i][j], b.v[i][j]))
                return 0;
    return 1;
}

static StMat st_plus(StMat a, StMat b)
{
    st_same_shape(a, b);
    for (int i = 0; i < a.rows; ++i)
        for (int j = 0; j < a.cols; ++j)
            a.v[i][j] = add(a.v[i][j], b.v[i][j]);
    return a;
}

static StMat st_minus(StMat a, StMat b)
{
    st_same_shape(a, b);
    for (int i = 0; i < a.rows; ++i)
        for (int j = 0; j < a.cols; ++j)
            a.v[i][j] = sub(a.v[i][j], b.v[i][j]);
    return a;
}

static StMat st_mul(StMat a, StMat b)
{
    require(a.cols == b.rows, "matrix product size mismatch");
    StMat c = {.rows = a.rows, .cols = b.cols};
    for (int i = 0; i < c.rows; ++i)
        for (int j = 0; j < c.cols; ++j) {
            Q sum = qi(0);
            for (int k = 0; k < a.cols; ++k)
                sum = add(sum, mul(a.v[i][k], b.v[k][j]));
            c.v[i][j] = sum;
        }
    return c;
}

/* Symmetric elimination gives the successive diagonal entries of D in
 * LDL^T. Leading Schur complements are valid only after a positive pivot. */
static void st_pd(StMat a, int read_pivots)
{
    require(st_equal(a, st_trans(a)), "asymmetric matrix");
    for (int k = 0; k < a.rows; ++k) {
        Q d = a.v[k][k];
        require(signq(d) > 0, "nonpositive LDL pivot");
        if (read_pivots)
            require(eq(d, read_q()), "wrong LDL pivot");
        for (int i = k + 1; i < a.rows; ++i) {
            Q l = divq(a.v[i][k], d);
            for (int j = k + 1; j < a.rows; ++j)
                a.v[i][j] = sub(a.v[i][j], mul(l, a.v[k][j]));
        }
    }
}

/* Reduce the left block and carry any appended right hand side along.
 * The return value counts pivots in the left block only. */
static int st_reduce(StRows *u, int n, int left, int width)
{
    int r = 0;
    for (int c = 0; c < left && r < n; ++c) {
        int k = r;
        while (k < n && !signq(u->v[k][c]))
            ++k;
        if (k == n)
            continue;
        Q pivot = u->v[k][c];
        for (int j = c; j < width; ++j) {
            Q tmp = u->v[k][j];
            u->v[k][j] = u->v[r][j];
            u->v[r][j] = divq(tmp, pivot);
        }
        for (int i = 0; i < n; ++i) {
            if (i == r || !signq(u->v[i][c]))
                continue;
            Q scale = u->v[i][c];
            for (int j = c; j < width; ++j)
                u->v[i][j] = sub(u->v[i][j], mul(scale, u->v[r][j]));
        }
        ++r;
    }
    return r;
}

static void st_block(StRows *u, int offset, StMat a)
{
    require(offset >= 0 && offset + a.cols <= ST_WIDTH, "matrix too wide");
    for (int i = 0; i < a.rows; ++i)
        for (int j = 0; j < a.cols; ++j)
            u->v[i][offset + j] = a.v[i][j];
}

static void st_krylov(StRows *u, StMat a, StMat b)
{
    for (int k = 0; k < a.rows; ++k) {
        st_block(u, k * b.cols, b);
        if (k + 1 < a.rows)
            b = st_mul(a, b);
    }
}

static int st_kalman(StMat a, StMat b)
{
    StRows u;
    st_krylov(&u, a, b);
    int width = a.rows * b.cols;
    return st_reduce(&u, a.rows, width, width);
}

static int st_pbh(StMat a, StMat b, Q lambda)
{
    StRows u;
    int n = a.rows;
    st_block(&u, 0, st_minus(st_scalar(n, lambda), a));
    st_block(&u, n, b);
    return st_reduce(&u, n, n + b.cols, n + b.cols);
}

/* Faddeev-LeVerrier from the top coefficient down. The claim is in
 * ascending order, regardless of how its coefficients were obtained. */
static void st_characteristic(StMat a, const Q *claim)
{
    int n = a.rows;
    require(eq(claim[n], qi(1)), "nonmonic characteristic polynomial");
    StMat b = st_scalar(n, qi(1));
    for (int k = 1; k <= n; ++k) {
        b = st_mul(a, b);
        Q trace = qi(0);
        for (int i = 0; i < n; ++i)
            trace = add(trace, b.v[i][i]);
        Q coeff = divq(neg(trace), qi(k));
        require(eq(coeff, claim[n-k]), "wrong characteristic polynomial");
        if (k < n)
            b = st_plus(b, st_scalar(n, coeff));
    }
}

static void st_system(int n, int m, int p)
{
    StMat a = st_read(n, n);
    StMat b = st_read(n, m);
    StMat c = st_read(p, n);
    StMat at = st_trans(a), ct = st_trans(c);
    Q eig[ST_N], poly[ST_N + 1];

    /* Require the complete factorization, including multiplicities.
     * A partial list could hide a PBH failure. */
    poly[0] = qi(1);
    for (int k = 0; k < n; ++k) {
        eig[k] = read_q();
        poly[k+1] = poly[k];
        for (int j = k; j > 0; --j)
            poly[j] = sub(poly[j-1], mul(eig[k], poly[j]));
        poly[0] = mul(neg(eig[k]), poly[0]);
    }
    st_characteristic(a, poly);
    int rc = st_kalman(a, b), ro = st_kalman(at, ct);
    require(read_int(0, n) == rc, "wrong controllability rank");
    require(read_int(0, n) == ro, "wrong observability rank");
    int control = 1, observe = 1;
    for (int k = 0; k < n; ++k) {
        int uc = st_pbh(a, b, eig[k]), uo = st_pbh(at, ct, eig[k]);
        require(read_int(0, n) == uc, "wrong control PBH rank");
        require(read_int(0, n) == uo, "wrong observation PBH rank");
        control &= uc == n;
        observe &= uo == n;
    }
    require(control == (rc == n) && observe == (ro == n), "PBH disagreement");
}

static void st_obstruction(int n, int m)
{
    StMat a = st_read(n, n);
    StMat b = st_read(n, m);
    Q lambda = read_q();
    StMat v = st_read(1, n);
    require(signq(lambda) >= 0, "stable mode");
    int nonzero = 0;
    for (int j = 0; j < n; ++j)
        nonzero |= signq(v.v[0][j]) != 0;
    require(nonzero, "zero eigenvector");
    require(st_equal(st_mul(v, a), st_mul(st_scalar(1, lambda), v)),
            "wrong left eigenvector");
    StMat vb = st_mul(v, b);
    for (int j = 0; j < m; ++j)
        require(!signq(vb.v[0][j]), "input reaches mode");
    require(st_pbh(a, b, lambda) < n, "no PBH defect");
}

static void st_placement(int n)
{
    StMat a = st_read(n, n);
    StMat b = st_read(n, 1);
    Q desired[ST_N + 1];
    for (int i = 0; i <= n; ++i)
        desired[i] = read_q();
    StMat gain = st_read(1, n);
    require(eq(desired[n], qi(1)), "nonmonic pole target");

    /* Solve W X = phi(A) for the Krylov matrix W. The final row of X
     * is the Ackermann gain, with feedback u = -Kx. */
    StMat phi = st_scalar(n, desired[n]);
    for (int i = n - 1; i >= 0; --i)
        phi = st_plus(st_mul(a, phi), st_scalar(n, desired[i]));
    StRows u;
    st_krylov(&u, a, b);
    st_block(&u, n, phi);
    require(st_reduce(&u, n, n, 2*n) == n, "singular controllability matrix");
    for (int i = 0; i < n; ++i)
        require(eq(gain.v[0][i], u.v[n-1][n+i]), "incorrect Ackermann gain");
    st_characteristic(st_minus(a, st_mul(b, gain)), desired);
}

static void st_lqr(int n, int m, int discrete)
{
    StMat a = st_read(n, n);
    StMat b = st_read(n, m);
    StMat q = st_read(n, n);
    StMat r = st_read(m, m);
    StMat p = st_read(n, n);
    StMat k = st_read(m, n);
    st_pd(q, 0);
    st_pd(r, 0);
    st_pd(p, 1);

    /* Stationarity identifies K uniquely by a positive definite linear
     * system. Substitution eliminates the inverse in the Riccati equation. */
    StMat btp = st_mul(st_trans(b), p);
    StMat lhs = r, rhs = btp;
    if (discrete) {
        lhs = st_plus(r, st_mul(btp, b));
        st_pd(lhs, 0);
        rhs = st_mul(btp, a);
    }
    require(st_equal(st_mul(lhs, k), rhs), "wrong feedback gain");
    StMat closed = st_minus(a, st_mul(b, k));
    StMat pf = st_mul(p, closed);
    StMat reduced = discrete
        ? st_minus(p, st_mul(st_trans(a), pf))
        : st_minus(st_minus(st_scalar(n, qi(0)), st_mul(st_trans(a), p)), pf);
    require(st_equal(q, reduced), "nonzero Riccati residual");

    /* Recompute the Lyapunov decrease using only F = A-BK and P. */
    StMat ftp = st_trans(pf);
    StMat decrease = discrete
        ? st_minus(p, st_mul(ftp, closed))
        : st_minus(st_scalar(n, qi(0)), st_plus(ftp, pf));
    st_pd(decrease, 0);
}

static void st_bounded_real(int n, int m, int outputs)
{
    StMat a = st_read(n, n);
    StMat b = st_read(n, m);
    StMat c = st_read(outputs, n);
    Q gamma = read_q();
    require(signq(gamma) > 0, "nonpositive gain bound");
    StMat p = st_read(n, n);
    st_pd(p, 1);
    StMat pa = st_mul(p, a);
    StMat pb = st_mul(p, b);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < m; ++j)
            pb.v[i][j] = divq(pb.v[i][j], gamma);
    StMat loss = st_plus(st_mul(pb, st_trans(pb)), st_mul(st_trans(c), c));
    StMat residual = st_plus(st_plus(pa, st_trans(pa)), loss);
    st_pd(st_minus(st_scalar(n, qi(0)), residual), 1);
}

static int verify_state(const char *tag)
{
    if (!strcmp(tag, "PLACE")) {
        st_placement(read_int(1, ST_N));
        return 1;
    }
    int sys = !strcmp(tag, "SYS"), brl = !strcmp(tag, "BRL");
    int obstruction = !strcmp(tag, "OBSTRUCT");
    int care = !strcmp(tag, "CARE"), dare = !strcmp(tag, "DARE");
    if (!(sys || brl || obstruction || care || dare))
        return 0;
    int n = read_int(1, ST_N);
    int m = read_int(1, ST_N);
    if (sys)
        st_system(n, m, read_int(1, ST_N));
    else if (brl)
        st_bounded_real(n, m, read_int(1, ST_N));
    else if (obstruction)
        st_obstruction(n, m);
    else
        st_lqr(n, m, dare);
    return 1;
}

#endif
