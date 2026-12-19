/* Measure a fresh process without inheriting the Python driver's memory peak. */
#define _DEFAULT_SOURCE
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) {
        perror("clock_gettime");
        exit(1);
    }
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    struct rusage usage;
    int status;
    uint64_t start = now();
    pid_t pid = fork();
    if (pid < 0) {
        perror("fork");
        return 1;
    }
    if (!pid) {
        execvp(argv[1], argv + 1);
        perror("execvp");
        _exit(1);
    }
    if (wait4(pid, &status, 0, &usage) != pid) {
        perror("wait4");
        return 1;
    }
    uint64_t duration = now() - start;
    if (!WIFEXITED(status) || WEXITSTATUS(status)) return 1;
    printf("%" PRIu64 " %ld\n", duration, usage.ru_maxrss);
    return 0;
}
