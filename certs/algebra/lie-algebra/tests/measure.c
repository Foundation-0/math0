/* Linux benchmark driver. A small launcher avoids including the Python test
   process's resident memory in the pre-exec high-water mark of a C run. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <spawn.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

int main(int argc, char **argv) {
    pid_t pid;
    struct rusage usage;
    struct timespec begin, end;
    int status;
    if (argc < 2 || clock_gettime(CLOCK_MONOTONIC, &begin)) return 1;
    if (posix_spawnp(&pid, argv[1], NULL, NULL, argv + 1, environ)) return 1;
    if (wait4(pid, &status, 0, &usage) != pid || status) return 1;
    if (clock_gettime(CLOCK_MONOTONIC, &end)) return 1;
    int64_t seconds = end.tv_sec - begin.tv_sec;
    if (seconds < 0 || seconds > 3600) return 1;
    int64_t ns = seconds * INT64_C(1000000000) + end.tv_nsec - begin.tv_nsec;
    printf("%" PRId64 " %ld\n", ns, usage.ru_maxrss);
    return 0;
}
