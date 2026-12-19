#include "verify.h"
#include "sha256.h"

#include <stdio.h>
#include <stdlib.h>

static FILE *input;
static Sha256 hash;
static size_t records;
static int token;

void check(int condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "reject near record %zu: %s\n", records + 1, message);
        exit(EXIT_FAILURE);
    }
}

static int next_byte(void)
{
    static unsigned char buf[8192];
    static size_t offset, count;
    if (offset == count) {
        count = fread(buf, 1, sizeof buf, input);
        check(!ferror(input), "read failed");
        if (!count)
            return EOF;
        sha_update(&hash, buf, count);
        offset = 0;
    }
    return buf[offset++];
}

static void consume(int expected)
{
    check(token == expected, "noncanonical record or wrong tag");
    token = next_byte();
}

void begin(const char *tag)
{
    while (*tag)
        consume(*tag++);
}

wide number(void)
{
    consume(' ');
    int negative = token == '-';
    if (negative)
        consume('-');
    if (token == '0') {
        check(!negative, "negative zero");
        consume('0');
        return 0;
    }
    check(token >= '1' && token <= '9', "expected an integer");
    wide value = 0;
    do {
        int digit = token - '0';
        value = add(mul(value, 10), negative ? -digit : digit);
        token = next_byte();
    } while (token >= '0' && token <= '9');
    return value;
}

void expect(wide expected)
{
    check(number() == expected, "incorrect certificate value");
}

void end(void)
{
    consume('\n');
    ++records;
}

int main(int argc, char **argv)
{
    check(argc == 2, "usage: verify FILE");
    input = fopen(argv[1], "rb");
    check(input != NULL, "open failed");
    sha_init(&hash);
    token = next_byte();
    begin("CERT");
    expect(1);
    end();
    groups();
    young();
    molien();
    begin("END");
    expect(records);
    end();
    check(token == EOF, "trailing data");
    check(fclose(input) == 0, "close failed");
    char digest[65];
    sha_finish(&hash, digest);
    puts(digest);
    return EXIT_SUCCESS;
}
