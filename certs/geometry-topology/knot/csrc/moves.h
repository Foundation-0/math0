#ifndef KNOT_CERT_MOVES_H
#define KNOT_CERT_MOVES_H

enum { PATH_LIMIT = 15 };

/* A knot is traversed in the order of its outgoing edge labels.
   Crossing identities survive deletions, so array slots may become empty. */
struct move_state {
    int length, visit[2*PATH_LIMIT], sign[PATH_LIMIT+1];
};

/* For the single input stream, prohibit repeated locked starts even after
   rebasing, reversing, relabeling, changing all heights or reflecting. */
static int new_start(struct move_state *p)
{
    static unsigned char previous[82][2*PATH_LIMIT];
    static int count;
    unsigned char best[2*PATH_LIMIT];
    int n = p->length;
    if (count == 82) return 0;
    memset(best, 255, sizeof best);
    for (int k = 0; k < n; ++k) {
        for (int dir = -1; dir <= 1; dir += 2) {
            unsigned char key[2*PATH_LIMIT] = {0};
            int order[PATH_LIMIT+1] = {0}, used = 0, first = p->visit[k];
            for (int i = 0; i < n; ++i) {
                int x = p->visit[(k+dir*i+n)%n], u = abs(x);
                if (!order[u]) order[u] = ++used;
                key[i] = 4*order[u] + (x*first > 0)
                         + 2*(p->sign[u] == p->sign[abs(first)]);
            }
            if (memcmp(key, best, sizeof best) < 0) memcpy(best, key, sizeof best);
        }
    }
    for (int i = 0; i < count; ++i)
        if (!memcmp(previous[i], best, sizeof best)) return 0;
    memcpy(previous[count++], best, sizeof best);
    return 1;
}

/* target 0 checks a locked start. Positive targets select a face by
   crossing mask and perform the corresponding move. The empty endpoint
   uses -1, and -2 checks a nonempty intermediate stage without a move.
   Read the rotation from the signs, with one dart per PD port. */
static int move_check(struct move_state *path, int target, int expected[][5])
{
    int length = path->length, n = length/2;
    if (!length)
        return target == -1 && trivial(0, (int [PATH_LIMIT][5]){{0}});
    if ((target < 0 && target != -2) || length < 2 || length > 2*PATH_LIMIT || length % 2)
        return 0;
    int pd[PATH_LIMIT][5] = {{0}}, labels[PATH_LIMIT] = {0};
    int under[PATH_LIMIT+1] = {0}, over[PATH_LIMIT+1] = {0}, count = 0;
    for (int i = 0; i < length; ++i) {
        int x = path->visit[i];
        if (!x || x < -PATH_LIMIT || x > PATH_LIMIT)
            return 0;
        int *slot = x > 0 ? &over[x] : &under[-x];
        if (*slot)
            return 0;
        *slot = i+1;
    }
    for (int k = 1; k <= PATH_LIMIT; ++k) {
        if (!over[k] && !under[k])
            continue;
        int s = path->sign[k];
        if (!over[k] || !under[k] || (s != -1 && s != 1))
            return 0;
        labels[count] = k;
        int *r = pd[count++];
        r[0] = s;
        r[1] = under[k] > 1 ? under[k]-1 : length;
        r[3] = under[k];
        r[3-s] = over[k] > 1 ? over[k]-1 : length;
        r[3+s] = over[k];
    }
    if (count != n || (expected && memcmp(pd, expected, sizeof(pd[0])*n)))
        return 0;
    int used[4*PATH_LIMIT] = {0}, mate[4*PATH_LIMIT], first[2*PATH_LIMIT+1] = {0};
    for (int d = 0; d < 4*n; ++d) {
        int e = pd[d/4][1+d%4];
        if (first[e]) {
            int a = first[e]-1;
            mate[a] = d;
            mate[d] = a;
        } else {
            first[e] = d+1;
        }
    }
    int faces = 0, order = 0, triangle[3] = {0};
    for (int d = 0; d < 4*n; ++d) {
        if (used[d])
            continue;
        ++faces;
        int h = d, mask = 0, size = 0, repeat = 0;
        int top = 0, bottom = 0, edges[3] = {0};
        do {
            used[h] = 1;
            int k = mate[h], bit = 1 << (labels[h/4]-1);
            repeat |= mask & bit;
            mask |= bit;
            top += (h & k & 1);
            bottom += !((h | k) & 1);
            if (size < 3)
                edges[size] = pd[h/4][1+h%4];
            ++size;
            h = (k & ~3) | ((k + 1) & 3);
        } while (h != d);
        if (size > 3 || repeat || (size > 1 && !(top && bottom)))
            continue;
        if (!target)
            return 0;  /* A reduction or slide exists. */
        if (mask != target)
            continue;
        if (size == 2 && pd[d/4][0] == pd[mate[d]/4][0])
            return 0;
        if (size == 3) {
            if (order)
                return 0;
            memcpy(triangle, edges, sizeof triangle);
        }
        order = size;
    }
    if (faces != n+2 || !trivial(n, pd))
        return 0;
    if (target <= 0)
        return 1;
    if (!order)
        return 0;
    if (order < 3) {
        int j = 0;
        for (int i = 0; i < length; ++i)
            if (!(target & (1 << (abs(path->visit[i])-1))))
                path->visit[j++] = path->visit[i];
        path->length = j;
    } else {
        for (int t = 0; t < 3; ++t) {
            int a = triangle[t]-1, b = (a+1) % length;
            int tmp = path->visit[a];
            path->visit[a] = path->visit[b];
            path->visit[b] = tmp;
        }
    }
    return 1;
}

/* n is the largest assigned crossing label, including any already erased. */
static int move_add(struct move_state *state, int n, const int proof[5])
{
    struct move_state start = *state;
    int a = proof[0], b = proof[1], sign = proof[2];
    if (n < 0 || n > PATH_LIMIT-2 || start.length > 2*PATH_LIMIT-4 ||
        a < 0 || a >= start.length || b <= a+2 || b > start.length+2 ||
        (sign != 1 && sign != -1) || (unsigned)proof[3] > 1 ||
        (unsigned)proof[4] > 1)
        return 0;
    struct move_state path = start;
    path.length += 4;
    path.sign[n+1] = sign;
    path.sign[n+2] = -sign;
    int x = proof[3] ? n+1 : -(n+1), y = proof[3] ? n+2 : -(n+2);
    for (int i = 0, j = 0; i < path.length; ++i) {
        if (i == a)
            path.visit[i] = x;
        else if (i == a+1)
            path.visit[i] = y;
        else if (i == b)
            path.visit[i] = proof[4] ? -y : -x;
        else if (i == b+1)
            path.visit[i] = proof[4] ? -x : -y;
        else
            path.visit[i] = start.visit[j++];
    }
    struct move_state back = path;
    if (!move_check(&back, 3 << n, NULL) || back.length != start.length ||
        memcmp(back.visit, start.visit, sizeof(int)*start.length))
        return 0;
    *state = path;
    return 1;
}

/* Header: two visit offsets in the enlarged word, first crossing sign,
   first inserted strand over, opposite visit order on the other strand.
   The remaining entries are bit sets of crossing labels (bit k-1 for k). */
static int locked_path(int n, int pd[][5], int *proof, int size)
{
    if ((n != 9 && n != 10) || size < 6 || size > 32)
        return 0;
    struct move_state start = { .length = 2*n };
    for (int i = 0; i < n; ++i) {
        int s = pd[i][0];
        if (s != 1 && s != -1)
            return 0;
        int u = pd[i][3], v = pd[i][3+s];
        if (u < 1 || u > 2*n || v < 1 || v > 2*n)
            return 0;
        start.sign[i+1] = s;
        start.visit[u-1] = -(i+1);
        start.visit[v-1] = i+1;
    }
    if (!move_check(&start, 0, pd) || !new_start(&start))
        return 0;
    struct move_state path = start;
    if (!move_add(&path, n, proof))
        return 0;
    for (int j = 5; j < size; ++j)
        if (proof[j] <= 0 || !move_check(&path, proof[j], NULL))
            return 0;
    return move_check(&path, -1, NULL);
}

/* Parse a canonical signed decimal with at most two digits. */
static int move_number(const char **text, int *out)
{
    const char *p = *text;
    int minus = *p == '-';
    p += minus;
    if (*p < '0' || *p > '9')
        return 0;
    int x = *p++ - '0';
    if (!x && (minus || (*p >= '0' && *p <= '9')))
        return 0;
    if (*p >= '0' && *p <= '9')
        x = 10*x + (*p++ - '0');
    if (*p && *p != ' ' && *p != ',')
        return 0;
    *out = minus ? -x : x;
    *text = p;
    return 1;
}

/* One NUL-terminated row of the eleven-crossing census supplement. */
static int eleven_line(char *line)
{
    const char *p = line;
    struct move_state path = { .length = 22 };
    for (int j = 0; j < 22; ++j) {
        int x;
        if (!move_number(&p, &x) || x < -11 || x > 11 || !x || *p != ' ')
            return 0;
        path.visit[j] = x;
        ++p;
    }
    for (int j = 1; j <= 11; ++j) {
        if (*p != '-' && *p != '+')
            return 0;
        path.sign[j] = *p++ == '+' ? 1 : -1;
    }
    if (!move_check(&path, 0, NULL) || !new_start(&path))
        return 0;
    int largest = 11, steps = 0;
    while (*p) {
        if (*p != ' ' || ++steps > 40)
            return 0;
        int fields[5], count = 0;
        do {
            ++p;
            if (count == 5 || !move_number(&p, &fields[count]))
                return 0;
            ++count;
        } while (*p == ',');
        if (count == 5) {
            /* The file gives offsets in the word BEFORE insertion. */
            fields[1] += 2;
            if (largest > PATH_LIMIT-2 || !move_check(&path, -2, NULL) ||
                !move_add(&path, largest, fields))
                return 0;
            largest += 2;
        } else {
            if (count > 3)
                return 0;
            int mask = 0;
            for (int j = 0; j < count; ++j) {
                int label = fields[j];
                if (label < 1 || label > largest || (j && label <= fields[j-1]))
                    return 0;
                mask |= 1 << (label-1);
            }
            if (!move_check(&path, mask, NULL))
                return 0;
        }
    }
    return move_check(&path, -1, NULL);
}

#endif
