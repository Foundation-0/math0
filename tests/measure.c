/* Launch from a small process so the child does not inherit the Python
   test runner's resident set in its pre-exec high-water mark. Linux wait4
   reports peak RSS in KiB. Only the child writes the verification digest. */
#define _DEFAULT_SOURCE
#include <inttypes.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

int main(int argc, char **argv)
{
    struct timespec start, finish;
    struct rusage usage;
    int status;
    if (argc < 2 || clock_gettime(CLOCK_MONOTONIC, &start))
        return 1;
    pid_t child = fork();
    if (child < 0)
        return 1;
    if (child == 0) {
        execvp(argv[1], argv + 1);
        _exit(127);
    }
    if (wait4(child, &status, 0, &usage) != child || status != 0 ||
        clock_gettime(CLOCK_MONOTONIC, &finish))
        return 1;
    int64_t seconds = finish.tv_sec - start.tv_sec;
    if (seconds < 0 || seconds > 3600)
        return 1;
    int64_t ns = seconds * INT64_C(1000000000) + finish.tv_nsec - start.tv_nsec;
    printf("%" PRId64 " %ld\n", ns, usage.ru_maxrss);
    return 0;
}
