/* Linux wait4 gives per-command peak RSS. Fork from a small native process
 * so the benchmark controller's Python heap is excluded from the child. */
#define _DEFAULT_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

int main(int argc, char **argv)
{
    if (argc < 2) return 2;
    struct timespec start, end;
    if (clock_gettime(CLOCK_MONOTONIC, &start)) return 2;
    pid_t child = fork();
    if (child < 0) return 2;
    if (child == 0) {
        execv(argv[1], argv + 1);
        _exit(127);
    }
    int status;
    struct rusage usage;
    if (wait4(child, &status, 0, &usage) != child || !WIFEXITED(status) ||
        WEXITSTATUS(status) || clock_gettime(CLOCK_MONOTONIC, &end)) return 2;
    int64_t ns = (end.tv_sec - start.tv_sec) * INT64_C(1000000000) +
                 end.tv_nsec - start.tv_nsec;
    printf("%" PRId64 " %ld\n", ns, usage.ru_maxrss);
    return 0;
}
