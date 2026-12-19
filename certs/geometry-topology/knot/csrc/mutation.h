#ifndef KNOT_CERT_MUTATION_H
#define KNOT_CERT_MUTATION_H

/* The caller also checks the oriented sphere embeddings. Pair the
   half-edges without assuming any particular numbering of PD labels. */
static int mut_pairs(int n, int pd[][5], int twin[44])
{
    int first[23] = {0};
    for (int h = 0; h < 4*n; ++h) {
        int e = pd[h / 4][1 + h % 4];
        int s = pd[h / 4][0];
        if (e < 1 || e > 2*n || first[e] < 0 || (s != 1 && s != -1))
            return 0;
        if (first[e]) {
            int k = first[e] - 1;
            twin[h] = k;
            twin[k] = h;
            first[e] = -1;
        } else {
            first[e] = h + 1;
        }
    }
    for (int e = 1; e <= 2*n; ++e)
        if (first[e] != -1)
            return 0;
    return 1;
}

/* Check both sides are connected, and deleting the exterior leaves
   all four ports on one boundary circle of a regular neighborhood. */
static int half_turn(int from[][5], int to[][5])
{
    int twin[44], cut[4], size = 0;
    if (!mut_pairs(11, from, twin))
        return 0;
    for (int side = 0; side < 2; ++side) {
        unsigned mask = side ? 0x7c0u : 0x03fu;
        unsigned reached = side ? 1u << 6 : 1u;
        for (int pass = 0; pass < 6; ++pass)
            for (int d = 0; d < 44; ++d)
                if ((reached >> (d / 4)) & 1u)
                    reached |= (1u << (twin[d] / 4)) & mask;
        if (reached != mask)
            return 0;
    }
    int h = -1;
    for (int d = 0; d < 24; ++d) {
        if (twin[d] >= 24) {
            h = d;
            ++size;
        }
    }
    if (size != 4)
        return 0;
    unsigned seen = 0;
    for (int i = 0; i < 4; ++i) {
        if (seen & (1u << h))
            return 0;
        seen |= 1u << h;
        cut[i] = h;
        for (int k = 0; k < 24; ++k) {
            h = (h & ~3) + ((h + 3) % 4);
            if (twin[h] >= 24)
                break;
            h = twin[h];
        }
        if (twin[h] < 24)
            return 0;
    }
    if (h != cut[0])
        return 0;

    /* A half-turn exchanges opposite ports. Reverse the orientation
       of both local strands at every crossing outside the disk. */
    for (int d = 0; d < 44; ++d) {
        int i = d / 4, src = d < 24 ? d : d ^ 2;
        for (int j = 0; j < 4; ++j)
            if (cut[j] == d)
                src = cut[j ^ 2];
        if (to[i][0] != from[i][0] ||
            to[i][1 + d % 4] != from[src / 4][1 + src % 4])
            return 0;
    }
    return 1;
}

/* Six three-bit images encode a permutation. Zero means unknown. */
static unsigned mut_image(unsigned p, unsigned i)
{
    return (p >> (3 * i)) & 7u;
}

static int mut_is_cycle(unsigned p)
{
    unsigned x = 0;
    for (int k = 1; k <= 6; ++k) {
        x = mut_image(p, x);
        if (!x)
            return k == 6;
    }
    return 0;
}

static unsigned mut_conjugate(unsigned g, unsigned x, int sign)
{
    if (sign < 0) {
        unsigned inv = 0;
        for (unsigned i = 0; i < 6; ++i)
            inv |= i << (3 * mut_image(g, i));
        g = inv;
    }
    unsigned out = 0;
    for (unsigned i = 0; i < 6; ++i)
        out |= mut_image(g, mut_image(x, i)) << (3 * mut_image(g, i));
    return out;
}

/* Iterate over the raw PD relations until a contradiction or a fixed
   point. At a fixed point every edge must have a uniquely forced color. */
static int mut_extend(int n, int pd[][5], int u, int v,
                      unsigned a, unsigned b, unsigned c)
{
    unsigned val[23] = {0};
    val[pd[0][1]] = a;
    val[pd[u][1]] = b;
    val[pd[v][1]] = c;
    int changed;
    do {
        changed = 0;
        for (int i = 0; i < n; ++i) {
            int *row = pd[i];
            unsigned g = val[row[2]], h = val[row[4]];
            if (g && h && g != h)
                return 0;
            if (!g && !h)
                continue;
            if (!g || !h) {
                g |= h;
                val[row[2]] = val[row[4]] = g;
                changed = 1;
            }
            int fwd = val[row[1]] != 0;
            unsigned x = val[row[fwd ? 1 : 3]];
            if (!x)
                continue;
            unsigned y = mut_conjugate(g, x, fwd ? row[0] : -row[0]);
            unsigned *dest = &val[row[fwd ? 3 : 1]];
            if (*dest && *dest != y)
                return 0;
            if (!*dest) {
                *dest = y;
                changed = 1;
            }
        }
    } while (changed);
    for (int i = 1; i <= 2*n; ++i)
        if (!val[i])
            return -1;
    return 1;
}

static int six_cycles(int n, int pd[][5])
{
    unsigned perms[120];
    int twin[44], size = 0;
    if ((n != 8 && n != 10 && n != 11) || !mut_pairs(n, pd, twin))
        return -1;
    /* Enumerate maps in base six and retain precisely the transitive ones. */
    for (unsigned m = 0; m < 46656; ++m) {
        unsigned p = 0, x = m;
        for (int i = 0; i < 6; ++i) {
            p |= (x % 6) << (3 * i);
            x /= 6;
        }
        if (mut_is_cycle(p)) {
            if (size >= 120)
                return -1;
            perms[size++] = p;
        }
    }
    if (size != 120)
        return -1;
    /* Equal seeds always give a valid constant coloring. If forward and
       backward propagation reaches every edge, this triple suffices. */
    unsigned a = perms[0];
    for (int u = 1; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (mut_extend(n, pd, u, v, a, a, a) != 1)
                continue;
            int total = 0;
            for (int i = 0; i < size; ++i) {
                for (int j = 0; j < size; ++j) {
                    int result = mut_extend(n, pd, u, v, a, perms[i], perms[j]);
                    if (result < 0)
                        return -1;
                    total += result;
                }
            }
            return total;
        }
    }
    return -1;
}

#endif
