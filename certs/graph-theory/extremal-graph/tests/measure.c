/* Use a small launcher to keep the Python test runner's high-water mark
   out of the child RSS measurement. Linux wait4 reports KiB. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc < 2) return EXIT_FAILURE;
    struct timespec begin, end;
    if (clock_gettime(CLOCK_MONOTONIC, &begin)) return EXIT_FAILURE;
    pid_t pid = fork();
    if (pid < 0) return EXIT_FAILURE;
    if (!pid) {
        execv(argv[1], &argv[1]);
        _exit(127);
    }
    int status;
    struct rusage usage;
    if (wait4(pid, &status, 0, &usage) != pid) return EXIT_FAILURE;
    if (clock_gettime(CLOCK_MONOTONIC, &end)) return EXIT_FAILURE;
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) return EXIT_FAILURE;
    int64_t seconds = end.tv_sec - begin.tv_sec;
    if (seconds < 0 || seconds >= INT64_MAX / 1000000000) return EXIT_FAILURE;
    int64_t ns = seconds * 1000000000 + end.tv_nsec - begin.tv_nsec;
    printf("%" PRId64 " %ld\n", ns, usage.ru_maxrss);
    return EXIT_SUCCESS;
}
