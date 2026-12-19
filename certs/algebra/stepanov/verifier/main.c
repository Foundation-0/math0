/* Restricted JSON reader for finite algebra certificates. No external library. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_BYTES 2097152
#define MAX_NODES 250000
enum Type { INTEGER, STRING, OBJECT, ARRAY };

typedef struct Node {
    enum Type type;
    const char *key, *string;
    int value, count, start;
} Node;

static Node nodes[MAX_NODES];
static int children[MAX_NODES], next_sibling[MAX_NODES];
static char buffer[MAX_BYTES + 1], *pos;
static int used, edges;

static void require(bool ok, const char *message)
{
    if (!ok) {
        fprintf(stderr, "reject: %s\n", message);
        exit(1);
    }
}

static void whitespace(void)
{
    while (*pos == ' ' || *pos == '\n' || *pos == '\t' || *pos == '\r') ++pos;
}

static const char *read_string(void)
{
    require(*pos == '"', "string expected");
    char *s = ++pos;
    while ((*pos >= 'a' && *pos <= 'z') || (*pos >= 'A' && *pos <= 'Z') ||
           (*pos >= '0' && *pos <= '9') || *pos == '_' || *pos == '-') ++pos;
    require(*pos == '"' && pos > s && pos - s <= 64, "invalid string");
    *pos++ = 0;
    return s;
}

static bool digit(char ch) { return '0' <= ch && ch <= '9'; }

static int parse(int depth)
{
    whitespace();
    require(depth <= 24 && used < MAX_NODES, "document too complex");
    int id = used++;
    Node *node = &nodes[id];
    if (*pos == '[' || *pos == '{') {
        bool object = *pos++ == '{';
        node->type = object ? OBJECT : ARRAY;
        char end = object ? '}' : ']';
        int head = -1, tail = -1;
        whitespace();
        if (*pos != end) {
            for (;;) {
                const char *key = NULL;
                if (object) {
                    require(node->count < 64, "object too large");
                    key = read_string();
                    for (int i = head; i != -1; i = next_sibling[i])
                        require(strcmp(key, nodes[i].key) != 0, "duplicate key");
                    whitespace();
                    require(*pos == ':', "separator expected");
                    ++pos;
                }
                int item = parse(depth + 1);
                nodes[item].key = key;
                if (tail == -1) head = item;
                else next_sibling[tail] = item;
                tail = item;
                next_sibling[item] = -1;
                ++node->count;
                whitespace();
                if (*pos != ',') break;
                ++pos;
                whitespace();
            }
        }
        require(*pos == end, "missing delimiter");
        ++pos;
        node->start = edges;
        for (int i = head; i != -1; i = next_sibling[i]) children[edges++] = i;
    } else if (*pos == '"') {
        node->type = STRING;
        node->string = read_string();
    } else {
        node->type = INTEGER;
        bool negative = *pos == '-';
        if (negative) ++pos;
        require(digit(*pos), "integer expected");
        require(*pos != '0' || (!negative && !digit(pos[1])), "noncanonical zero");
        __int128 n = 0;
        while (digit(*pos)) {
            n = 10*n + (*pos++ - '0');
            require(n <= INT32_MAX, "oversized integer");
        }
        node->value = (negative ? -1 : 1) * (int)n;
    }
    return id;
}

static const Node *get(const Node *obj, const char *key)
{
    require(obj->type == OBJECT, "object expected");
    for (int i = 0; i < obj->count; ++i) {
        const Node *n = &nodes[children[obj->start + i]];
        if (!strcmp(n->key, key)) return n;
    }
    require(false, "missing field");
    return NULL;
}

static void keys(const Node *obj, const char *names)
{
    int count = 0;
    while (*names) {
        size_t size = strcspn(names, " ");
        char name[65];
        require(size && size < sizeof(name), "invalid schema");
        memcpy(name, names, size);
        name[size] = 0;
        (void)get(obj, name);
        ++count;
        names += size;
        if (*names) ++names;
    }
    require(obj->count == count, "unexpected field");
}

static int len(const Node *array)
{
    require(array->type == ARRAY, "array expected");
    return array->count;
}

static const Node *at(const Node *array, int index)
{
    require(index >= 0 && index < len(array), "array index");
    return &nodes[children[array->start + index]];
}

static int number(const Node *node, int lo, int hi)
{
    require(node->type == INTEGER && node->value >= lo && node->value <= hi, "integer range");
    return node->value;
}

static bool equals(const Node *node, const char *value)
{
    return node->type == STRING && !strcmp(node->string, value);
}

#include "curves.h"
#include "kakeya.h"
#include "slice_rank.h"

int main(int argc, char **argv)
{
    require(argc == 2, "expected one certificate filename");
    FILE *fp = fopen(argv[1], "rb");
    require(fp != NULL, "cannot open file");
    size_t size = fread(buffer, 1, sizeof(buffer), fp);
    require(size <= MAX_BYTES && feof(fp) && !ferror(fp), "read failed or document too long");
    require(fclose(fp) == 0, "close failed");
    pos = buffer;
    const Node *root = &nodes[parse(0)];
    whitespace();
    require(pos == buffer + size, "trailing bytes");
    const Node *kind = get(root, "kind");
    if (equals(kind, "curve")) verify_curve(root);
    else if (equals(kind, "kakeya")) verify_kakeya(root);
    else if (equals(kind, "slice")) verify_slice(root);
    else require(false, "unknown kind");
    puts("verified");
    return 0;
}
