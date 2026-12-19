/* Three relaxations. Independently build the last comparison from four
   incidences, without relaxing the rank table in memory. */
static void relax_certify(void) {
    int r[256];
    for (int s = 0; s < 256; ++s) {
        int size = cm_card(s);
        r[s] = size < 4 ? size : 4;
        if (s == 51 || s == 195 || s == 60 || s == 204) r[s] = 3;
    }
    cm_counts counts = cm_axioms(8,r);
    require(counts.bases == 66, "relaxation basis count");
    cm_dual_checks(8,r);
    const int coordinates[] = {
        1,1,0,0,1,1,0,0,
        1,2,0,0,0,0,1,1,
        0,0,1,1,1,2,0,0,
        0,0,1,2,0,0,5,6
    };
    check_representation(8,r,4,coordinates,0);
    start("control.Vamos.Q");
    num(4); num(8);
    for (int i = 0; i < 32; ++i) num(coordinates[i]);
    end();

    tp_poly relaxed = tp_compute(r,8);
    const char *names[] = {"F7","Pappus","Vamos"};
    const int masks[] = {56,448,15};
    tp_entry *others[] = {tp_find("F7m"),tp_find("nonPappus"),NULL};
    for (int k = 0; k < 3; ++k) {
        const tp_entry *a = tp_find(names[k]);
        const int *b = others[k] ? others[k]->rank : r;
        const tp_poly *p = others[k] ? &others[k]->poly : &relaxed;
        for (int s = 0; s < (1<<a->n); ++s)
            require(b[s]-a->rank[s] == (s == masks[k]), "single rank change");
        for (int i = 0; i <= TP_N; ++i)
            for (int j = 0; j <= TP_N; ++j) {
                int diff = (i+j == 1) - (i == 1 && j == 1);
                require(p->c[i][j]-a->poly.c[i][j] == diff, "relaxation polynomial");
            }
        start("relax.%s",names[k]);
        num(masks[k]); num(a->rank[masks[k]]); num(b[masks[k]]);
        num(tp_eval(&a->poly,1,1)); num(tp_eval(p,1,1));
        end();
    }
}
