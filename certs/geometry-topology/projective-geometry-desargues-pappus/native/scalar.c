#include "geometry.h"

static Vec cross(Vec a, Vec b)
{
    return (Vec){a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x};
}

static int64_t dot(Vec a, Vec b)
{
    return a.x*b.x + a.y*b.y + a.z*b.z;
}

static void record(Test *t, size_t i, int64_t value)
{
    t->residual[i] = value;
    t->zero[i] = -(int64_t)(value == 0);
}

static void hexagon(const Triple p[6], size_t i, unsigned family, HexResult *r)
{
    /* Triangle edges wrap after three vertices. Pappus uses alternating bases. */
    static const int edge[FAMILIES][6][2] = {
        {{1,2}, {2,0}, {0,1}, {4,5}, {5,3}, {3,4}},
        {{0,4}, {1,5}, {2,3}, {3,1}, {4,2}, {5,0}},
        {{0,1}, {1,2}, {2,3}, {3,4}, {4,5}, {5,0}},
        {{0,1}, {1,2}, {2,3}, {3,4}, {4,5}, {5,0}}
    };
    Vec side[6], meet[3];
    for (int j = 0; j < 6; ++j) {
        const int *ab = edge[family][j];
        side[j] = cross(get(&p[ab[0]], i), get(&p[ab[1]], i));
        put(&r->side[j], i, side[j]);
    }
    for (int j = 0; j < 3; ++j) {
        meet[j] = cross(side[j], side[j+3]);
        put(&r->meet[j], i, meet[j]);
    }
    record(&r->test, i, dot(cross(meet[0], meet[1]), meet[2]));
}

static int64_t project(Vec minor, Vec line)
{
    if (line.z)
        return minor.z;
    return line.x ? minor.x : minor.y;
}

static void ratio(const Vec p[4], int64_t *num, int64_t *den)
{
    /* All four minors must use one chart on this line. */
    Vec line = cross(p[1], p[2]);
    *num = project(cross(p[0], p[2]), line) * project(cross(p[1], p[3]), line);
    *den = project(line, line) * project(cross(p[0], p[3]), line);
}

void scalar(const Batch *b, Results *r)
{
    for (unsigned f = 0; f < FAMILIES; ++f)
        for (size_t i = 0; i < LANES; ++i)
            hexagon(b->hex[f], i, f, &r->hex[f]);

    for (size_t i = 0; i < LANES; ++i) {
        Vec q = cross(get(&b->det[0], i), get(&b->det[1], i));
        put(&r->product, i, q);
        record(&r->det, i, dot(q, get(&b->det[2], i)));

        Vec p[4], image[4];
        Vec x = get(&b->row[0], i), y = get(&b->row[1], i), z = get(&b->row[2], i);
        for (int j = 0; j < 4; ++j) {
            p[j] = get(&b->point[j], i);
            image[j] = (Vec){dot(x, p[j]), dot(y, p[j]), dot(z, p[j])};
            put(&r->image[j], i, image[j]);
        }
        ratio(p, &r->num[i], &r->den[i]);
        ratio(image, &r->hnum[i], &r->hden[i]);
        record(&r->ratio, i, r->num[i]*r->hden[i] - r->hnum[i]*r->den[i]);
    }
}
