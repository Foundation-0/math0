/* One canonical JSON line, represented in preorder with subtree end offsets. */
enum { MAX_NODES = 65536, MAX_BYTES = 1048576, MAX_DEPTH = 16 };
typedef int Node;
static struct token {
    I number;
    int length, end;
} tree[MAX_NODES];
static int used;
static const char *cursor;

static bool digit(char c) {
    return '0' <= c && c <= '9';
}

static Node read_value(int depth) {
    check(depth <= MAX_DEPTH && used < MAX_NODES);
    Node n = used++;
    if (*cursor == '[') {
        ++cursor;
        tree[n].length = 0;
        if (*cursor != ']') {
            for (;;) {
                read_value(depth + 1);
                ++tree[n].length;
                if (*cursor != ',') break;
                ++cursor;
            }
        }
        check(*cursor == ']');
        ++cursor;
    } else {
        bool negative = *cursor == '-';
        if (negative) ++cursor;
        check(digit(*cursor));
        if (*cursor == '0') check(!negative && !digit(cursor[1]));
        const I bound = (1LL << 62) - 1;
        I value = 0;
        do {
            int d = *cursor++ - '0';
            check(value <= (bound - d) / 10);
            value = value * 10 + d;
        } while (digit(*cursor));
        tree[n].number = negative ? -value : value;
        tree[n].length = -1;
    }
    tree[n].end = used;
    return n;
}

static Node parse_line(const char *line) {
    used = 0;
    cursor = line;
    Node root = read_value(0);
    check(*cursor == '\n' && cursor[1] == '\0');
    return root;
}

static int len(Node n) {
    check(tree[n].length >= 0);
    return tree[n].length;
}

static Node at(Node n, int index) {
    check(index >= 0 && index < len(n));
    Node child = n + 1;
    while (index-- > 0) child = tree[child].end;
    return child;
}

static I num(Node n) {
    check(tree[n].length == -1);
    return tree[n].number;
}

static I val(Node n, int index) {
    return num(at(n, index));
}
