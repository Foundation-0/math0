#ifndef READER_H
#define READER_H

#include "sha256.h"

static FILE *input;
static Sha256 digest;
static size_t records, cursor, length;
static uint8_t line[4096];

/* The proof schedule fixes every tag and arity. No input controls a loop
   bound in a mathematical check or selects a weaker proof. */
static void start(const char *tag) {
    length = 0;
    for (;;) {
        int c = fgetc(input);
        require(c != EOF, "missing row or line ending");
        require(length < sizeof line, "row too long");
        line[length++] = (uint8_t)c;
        if (c == '\n') break;
    }
    cursor = strlen(tag);
    require(cursor < length && memcmp(tag, line, cursor) == 0, "wrong row tag");
    ++records;
}

static inline bool digit(uint8_t c) {
    return c >= '0' && c <= '9';
}

/* Accumulate a negative value directly, including the signed minimum.
   Every row ends with LF, so a run of digits always has a sentinel. */
static i128 read_decimal(void) {
    require(line[cursor] == ' ', "expected one space");
    ++cursor;
    bool minus = line[cursor] == '-';
    if (minus) ++cursor;
    require(digit(line[cursor]), "missing number");
    if (line[cursor] == '0')
        require(!minus && !digit(line[cursor+1]), "noncanonical zero");
    i128 value = 0;
    do {
        int d = line[cursor++] - '0';
        i128 scaled = mul(value, 10);
        value = minus ? sub(scaled, d) : add(scaled, d);
    } while (digit(line[cursor]));
    return value;
}

static i128 field(i128 expected) {
    i128 actual = read_decimal();
    if (actual != expected) {
        fprintf(stderr, "rejected: wrong field at row %zu\n", records);
        exit(EXIT_FAILURE);
    }
    return actual;
}

static void finish(void) {
    require(cursor == length - 1, "extra field or bad separator");
    sha_update(&digest, line, length);
}

static void complete(void) {
    require(fgetc(input) == EOF && !ferror(input), "trailing data or read error");
    require(fclose(input) == 0, "input close failed");
    char hex[65];
    sha_finish(&digest, hex);
    puts(hex);
}

#endif
