#include "engine.h"

#include <stdio.h>
#include <string.h>
#include <time.h>

/* Two discs sharing one spoke. The centre is vertex zero, and each
   (0,i,i+1) contributes a distinct edge to the rim. */
enum { SPOKES = 1024, CUT = 512, VERTICES = SPOKES+1, EDGES = 2*SPOKES-1 };

void make_fan(Complex *x) {
    memset(x, 0, sizeof(*x));
    x->length = 3;
    Level *v = x->level, *e = v+1, *t = v+2;
    int counts[PARTS] = {SPOKES, CUT, SPOKES-CUT+1, 1};
    for (int j = 0; j < PARTS; ++j) {
        v->f[j] = counts[j]+1;
        e->f[j] = 2*counts[j]-1;
        t->f[j] = counts[j]-1;
        x->chi[j] = 1;
    }
    v->beta = 1;
    e->rank = SPOKES;
    t->rank = SPOKES-1;
    v->mask[0] = 3;
    for (int i = 1; i <= SPOKES; ++i) {
        v->mask[i] = e->mask[i-1] = i < CUT ? 1 : i == CUT ? 3 : 2;
        e->face[i-1][0] = i+1;
        e->face[i-1][1] = -1;
        if (i == SPOKES)
            break;
        int rim = SPOKES+i-1;
        e->mask[rim] = t->mask[i-1] = i < CUT ? 1 : 2;
        e->face[rim][0] = i+2;
        e->face[rim][1] = -(i+1);
        t->face[i-1][0] = rim+1;
        t->face[i-1][1] = -(i+1);
        t->face[i-1][2] = i;
    }
}

/* The path 0..1536 is a spanning tree. Each later chord (0,i)
   reduces to zero by adding the i path edges in sequence. */
enum { GRAPH = 1537, CHORDS = 512, TRIALS = 7, TASKS = 3 };
static uint64_t graph[WIDTH * WORDS], work[WIDTH * WORDS];
static int32_t lower[VERTICES * EDGES];
static Complex fan;

static void prepare(void) {
    make_fan(&fan);
    expand(1, fan.level+1, VERTICES, lower);
    static Level edges;
    edges.f[UNION] = GRAPH-1 + CHORDS;
    for (int i = 0; i < GRAPH-1; ++i) {
        edges.face[i][0] = i+2;
        edges.face[i][1] = -(i+1);
    }
    for (int i = 0; i < CHORDS; ++i) {
        edges.face[GRAPH-1+i][0] = GRAPH-i;
        edges.face[GRAPH-1+i][1] = -1;
    }
    pack(1, &edges, UNION, GRAPH, graph);
}

/* All workloads consume and check their results. Include the copy needed
   to restore the destructive elimination input in every rank measurement. */
static double timed(int task, const Engine *engine) {
    const int runs[TASKS] = {5, 1, 2048};
    clock_t start = clock();
    for (int r = 0; r < runs[task]; ++r) {
        if (task == 0) {
            require(chain(engine, VERTICES, lower, 2, fan.level+2), "benchmark chain");
        } else if (task == 1) {
            memcpy(work, graph, WIDTH * ((GRAPH+63)/64) * sizeof(*work));
            require(rank_f2(engine, GRAPH, WIDTH, work) == GRAPH-1, "benchmark rank");
        } else {
            int chi[PARTS] = {0};
            for (int k = 0; k < fan.length; ++k) {
                const Level *s = fan.level+k;
                engine->euler(s->f[UNION], s->mask, k & 1 ? -1 : 1, chi);
            }
            require(!memcmp(chi, fan.chi, sizeof(chi)), "benchmark Euler");
        }
    }
    clock_t end = clock();
    require(start != (clock_t)-1 && end > start, "clock unavailable or too coarse");
    return (double)(end-start) * 1e6 / CLOCKS_PER_SEC / runs[task];
}

static double median(double sample[TRIALS]) {
    for (int i = 1; i < TRIALS; ++i) {
        double x = sample[i];
        int j = i;
        for (; j > 0 && x < sample[j-1]; --j)
            sample[j] = sample[j-1];
        sample[j] = x;
    }
    return sample[TRIALS/2];
}

void benchmark(int n, const Engine paths[]) {
    const char *names[TASKS] = {"chain", "rank_F2", "Euler_MV"};
    prepare();
    printf("median CPU us/batch, %d trials, fan f=(%d,%d,%d), graph f=(%d,%d)\n",
           TRIALS, VERTICES, EDGES, SPOKES-1, GRAPH, WIDTH);
    for (int t = 0; t < TASKS; ++t) {
        double samples[PATHS][TRIALS];
        for (int i = 0; i < n; ++i)
            (void)timed(t, paths+i);
        for (int r = 0; r < TRIALS; ++r) {
            for (int j = 0; j < n; ++j) {
                int i = (r+j) % n;
                samples[i][r] = timed(t, paths+i);
            }
        }
        double scalar = median(samples[0]);
        printf("%s scalar=%.3f", names[t], scalar);
        for (int i = 1; i < n; ++i) {
            double value = median(samples[i]);
            printf(" %s=%.3f (%.2fx)", paths[i].name, value, scalar/value);
        }
        putchar('\n');
    }
}
