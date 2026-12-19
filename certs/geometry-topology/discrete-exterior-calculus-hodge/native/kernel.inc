/* Same incidence traversal at one, four and eight independent flows per step. */
static ATTR void NAME(const Mesh *m, const Input *in, Output *out)
{
    for (int j = 0; j < BATCH; j += LANES) {
        REG div[V], cdiv[V], hdiv[V], grad[E], boundary_error[E];
        REG gc = ZERO(), gh = ZERO(), ch = ZERO();
        REG ww = ZERO(), gg = ZERO(), cc = ZERO(), hh = ZERO();
        for (int v = 0; v < V; ++v) {
            div[v] = ZERO();
            cdiv[v] = ZERO();
            hdiv[v] = ZERO();
        }

        for (int e = 0; e < E; ++e) {
            const int u = m->tail[e], v = m->head[e];
            REG w = SPLAT(m->weight[e]);
            REG x = READ(&in->flow[e][j]);
            REG g = SUB(READ(&in->alpha[v][j]), READ(&in->alpha[u][j]));
            REG c = READ(&in->coexact[e][j]);
            REG h = READ(&in->harmonic[e][j]);
            REG wx = MUL(w, x), wg = MUL(w, g), wc = MUL(w, c), wh = MUL(w, h);

            grad[e] = g;
            boundary_error[e] = SUB(ZERO(), wc);
            WRITE(&out->gradient[e][j], g);
            WRITE(&out->reconstructed[e][j], ADD(ADD(g, c), h));
            div[u] = SUB(div[u], wx);
            div[v] = ADD(div[v], wx);
            cdiv[u] = SUB(cdiv[u], wc);
            cdiv[v] = ADD(cdiv[v], wc);
            hdiv[u] = SUB(hdiv[u], wh);
            hdiv[v] = ADD(hdiv[v], wh);

            gc = ADD(gc, MUL(wg, c));
            gh = ADD(gh, MUL(wg, h));
            ch = ADD(ch, MUL(wc, h));
            ww = ADD(ww, MUL(wx, x));
            gg = ADD(gg, MUL(wg, g));
            cc = ADD(cc, MUL(wc, c));
            hh = ADD(hh, MUL(wh, h));
        }

        for (int f = 0; f < F; ++f) {
            REG curl = ZERO(), nil = ZERO(), hcurl = ZERO();
            REG beta = READ(&in->beta[f][j]);
            for (int k = 0; k < 3; ++k) {
                int e = m->edge[f][k];
                REG sign = SPLAT(m->sign[f][k]);
                curl = ADD(curl, MUL(sign, READ(&in->flow[e][j])));
                nil = ADD(nil, MUL(sign, grad[e]));
                hcurl = ADD(hcurl, MUL(sign, READ(&in->harmonic[e][j])));
                boundary_error[e] = ADD(boundary_error[e], MUL(sign, beta));
            }
            WRITE(&out->curl[f][j], curl);
            WRITE(&out->nil[f][j], nil);
            WRITE(&out->harmonic_curl[f][j], hcurl);
        }
        for (int e = 0; e < E; ++e)
            WRITE(&out->coexact_error[e][j], boundary_error[e]);
        for (int v = 0; v < V; ++v) {
            WRITE(&out->divergence[v][j], div[v]);
            WRITE(&out->harmonic_div[v][j], hdiv[v]);
            WRITE(&out->coexact_div[v][j], cdiv[v]);
        }

        WRITE(&out->dot[0][j], gc);
        WRITE(&out->dot[1][j], gh);
        WRITE(&out->dot[2][j], ch);
        WRITE(&out->energy[0][j], ww);
        WRITE(&out->energy[1][j], gg);
        WRITE(&out->energy[2][j], cc);
        WRITE(&out->energy[3][j], hh);
        WRITE(&out->balance[j], SUB(ww, ADD(gg, ADD(cc, hh))));
    }
}

#undef NAME
#undef ATTR
#undef LANES
#undef REG
#undef ZERO
#undef SPLAT
#undef READ
#undef WRITE
#undef ADD
#undef SUB
#undef MUL
