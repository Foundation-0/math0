/* A draw from the latent law selects a complete row of potential outcomes. */
static void verify_twin(const char *name, Reader *r)
{
    Q b[4], total = qi(0);
    for (int i = 0; i < 4; ++i) {
        b[i] = rat(r);
        require(qcmp(b[i], qi(0)) > 0, "bow support");
        total = qadd(total, b[i]);
    }
    require(qeq(total, qi(1)), "bow normalization");
    Q bound[2];
    bool bow = !strcmp(name, "bow");
    int t = !strcmp(name, "manski1");
    for (int k = 0; k < 2; ++k) {
        Q q[8], mass = qi(0);
        for (int u = 0; u < 8; ++u) {
            q[u] = rat(r);
            require(qcmp(q[u], qi(0)) >= 0, "negative latent mass");
            mass = qadd(mass, q[u]);
        }
        require(qeq(mass, qi(1)), "latent normalization");
        for (int y = 0; y < 2; ++y) {
            require(qeq(qadd(q[2*y], q[2*y+1]), b[y]), "untreated marginal");
            require(qeq(qadd(q[4+y], q[6+y]), b[2+y]), "treated marginal");
        }
        Q y0 = qadd(qadd(q[2], q[3]), qadd(q[6], q[7]));
        Q y1 = qadd(qadd(q[5], q[7]), qadd(q[1], q[3]));
        Q ace = qsub(y1, y0);
        require(qeq(rat(r), y0), "twin Y0");
        require(qeq(rat(r), y1), "twin Y1");
        require(qeq(rat(r), ace), "twin ACE");
        bound[k] = bow ? ace : (t ? y1 : y0);
    }
    require(qcmp(bound[0], bound[1]) < 0, "no target discrepancy");
    Q lo = bow ? qsub(qi(0), qadd(b[1], b[2])) : b[2*t+1];
    Q hi = bow ? qadd(b[0], b[3]) : qsub(qi(1), b[2*t]);
    require(qeq(bound[0], lo) && qeq(bound[1], hi), "extreme laws");
    require(qeq(rat(r), lo), "lower limit");
    require(qeq(rat(r), hi), "upper limit");
}
