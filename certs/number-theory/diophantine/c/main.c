/* A record is one ASCII line with single spaces and canonical decimal integers. */
#define _POSIX_C_SOURCE 200809L
#include "check.h"
#include <fcntl.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

enum { LIMIT = 65536 };
static char line[LIMIT + 2];
static char *cursor;
static jmp_buf failure;

void require(int ok)
{
    if (!ok) longjmp(failure, 1);
}

/* Use a symmetric domain to make abs and division by -1 safe. */
static Int checked(Int a)
{
    require((UInt)a != ((UInt)1 << 127));
    return a;
}

Int add(Int a, Int b)
{
    Int r;
    require(!__builtin_add_overflow(a, b, &r));
    return checked(r);
}

Int sub(Int a, Int b)
{
    Int r;
    require(!__builtin_sub_overflow(a, b, &r));
    return checked(r);
}

Int mul(Int a, Int b)
{
    Int r;
    require(!__builtin_mul_overflow(a, b, &r));
    return checked(r);
}

Int neg(Int a) { return sub(0, a); }

Int take(void)
{
    require(*cursor == ' ');
    ++cursor;
    int minus = *cursor == '-';
    if (minus) ++cursor;
    require(*cursor >= '0' && *cursor <= '9');
    if (*cursor == '0') {
        ++cursor;
        require(!minus && (*cursor == ' ' || *cursor == '\n'));
        return 0;
    }
    Int x = 0;
    while (*cursor >= '0' && *cursor <= '9')
        x = add(mul(x, 10), *cursor++ - '0');
    return minus ? neg(x) : x;
}

Int bounded(Int lo, Int hi)
{
    Int a = take();
    require(lo <= a && a <= hi);
    return a;
}

static int verify(size_t size)
{
    if (setjmp(failure)) return 0;
    require(size >= 3 && size <= LIMIT && line[size-1] == '\n');
    cursor = memchr(line, ' ', size);
    require(cursor != NULL);
    *cursor = '\0';
    require(strlen(line) == (size_t)(cursor - line));
    void (*check)(void) = NULL;
    if (!strcmp(line, "quadratic")) check = quadratic;
    else if (!strcmp(line, "lattice")) check = lattice;
    else if (!strcmp(line, "abc")) check = abc;
    else if (!strcmp(line, "torsion")) check = torsion;
    else require(0);
    *cursor = ' ';
    check();
    require(cursor == line + size - 1);
    return 1;
}

static int read_file(const char *path)
{
    int fd = open(path, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return 0;
    struct stat st;
    int ok = fstat(fd, &st) == 0 && S_ISREG(st.st_mode) &&
             st.st_size > 0 && st.st_size <= LIMIT;
    size_t n = 0;
    while (ok && n <= LIMIT) {
        ssize_t got = read(fd, line + n, LIMIT + 1 - n);
        if (got < 0) ok = 0;
        if (got <= 0) break;
        n += (size_t)got;
    }
    if (close(fd) != 0) ok = 0;
    return ok && n == (size_t)st.st_size && verify(n);
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--batch")) {
        /* One verdict per newline-delimited record, including oversized lines. */
        int c;
        size_t n = 0;
        while ((c = getchar()) != EOF) {
            if (n <= LIMIT) line[n++] = (char)c;
            if (c == '\n') {
                puts(verify(n) ? "verified" : "rejected");
                n = 0;
            }
        }
        if (n) puts("rejected");
        return ferror(stdin) || fflush(stdout) ? 2 : 0;
    }
    if (argc < 2) {
        fputs("usage: check FILE... | check --batch\n", stderr);
        return 2;
    }
    int bad = 0;
    for (int i = 1; i < argc; ++i) {
        int ok = read_file(argv[i]);
        puts(ok ? "verified" : "rejected");
        if (!ok) bad = 1;
    }
    return bad;
}
