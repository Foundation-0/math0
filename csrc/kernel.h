#ifndef MARTINGALE_KERNEL_H
#define MARTINGALE_KERNEL_H

#include <stddef.h>
#include <stdint.h>

enum mc_isa { MC_AUTO, MC_SCALAR, MC_AVX2, MC_AVX512F };
enum mc_status {
    MC_OK, MC_ARGUMENT, MC_UNSUPPORTED, MC_OVERFLOW,
    MC_FILTRATION, MC_UNPREDICTABLE, MC_CONDITIONAL
};

struct mc_stats {
    int64_t sum;
    size_t hits;
};

int mc_available(int isa);
int mc_best(void);

/*
 * Use one fixed-point scale and n > 0 equally likely leaves. Each input
 * matrix contains times * n entries in time-major order. Input matrices
 * may be null when times == 0. Provide disjoint buffers of the stated
 * lengths. Consume outputs only on MC_OK.
 *
 * terminal and maximum each have n entries. Maximum includes initial.
 * sum / n is the terminal mean. hits counts maxima >= threshold.
 * MC_OVERFLOW means some prefix or the final sum exceeds signed 64 bits.
 */
int mc_paths(int isa, size_t n, size_t times, int64_t initial, int64_t threshold,
             const int64_t *step, int64_t *terminal, int64_t *maximum,
             struct mc_stats *stats);

/*
 * atom[t,i] names the parent at time t for leaf i. Labels must be sorted
 * within rows, start from a trivial partition and refine over time.
 * The terminal partition consists of singletons. step[t,i] is the
 * increment from t to t+1 and must be measurable at t+1. drift[t,i] is
 * its claimed conditional mean given the parent, in the same units.
 */
int mc_drift(int isa, size_t n, size_t times, const int64_t *step,
             const int64_t *atom, const int64_t *drift);

#endif
