// Build each matrix from its connection sets. Write one matrix to stdout.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
using namespace std;

bool zeroQ(int x) {
  auto b = [x](int i) { return (x >> i) & 1; };
  return !(b(0) ^ b(1) ^ (b(0) * b(1)) ^ (b(2) * b(3)) ^ (b(4) * b(5)));
}
char extension(string id, int x, int y) {
  if (id == "j58") {
    x = (x + 64) % 66;
    y = (y + 64) % 66;
  }
  if (x > y)
    swap(x, y);
  if (y < 64)
    return zeroQ(x ^ y) ? '0' : '1';
  int j = y - 64;
  const uint64_t p[] = {0x1e00e100e100e100ULL, 0xe1001e001e001e00ULL,
                        0x1eeee11100000000ULL, 0xe1111eee00000000ULL,
                        0xee0011e100e100ULL,   0x1100ee1e001e00ULL};
  const uint64_t q[] = {0x3ffff333f333f333ULL, 0xfcccfccccffffcccULL};
  if (x < 64) {
    uint64_t mask = id == "j67" ? q[j] : (id == "k9" && j >= 4 ? 0 : p[j]);
    return (mask >> x & 1) ? '0' : '1';
  }
  int i = x - 64;
  if (id == "j58")
    return '0';
  if (id == "j67")
    return '1';
  if (id == "k8")
    return i / 2 == j / 2 ? '1' : '0';
  const string red[] = {"",         "0",         "11",        "110",
                        "1111",     "11000",     "110011",    "0000011",
                        "11110101", "001011110", "0011100111"};
  return red[j][i] == '1' ? '0' : '1';
}

const set<pair<int, int>> hits = {
    {0, 2},   {0, 4},   {0, 9},   {0, 16},  {1, 2},   {1, 3},
    {1, 14},  {2, 6},   {2, 11},  {3, 4},   {3, 7},   {3, 12},
    {5, 6},   {5, 9},   {5, 13},  {6, 8},   {7, 9},   {7, 15},
    {8, 12},  {8, 16},  {9, 10},  {10, 12}, {10, 14}, {11, 13},
    {11, 15}, {12, 13}, {13, 15}, {14, 15}, {14, 16}, {15, 16}};
char product(bool large, int i, int j) {
  if (i > j)
    swap(i, j);
  int w = large ? 5 : 3;
  int a = i / w, b = j / w, r = i % w, s = j % w;
  if (a == b || b == 17) {
    if (!large)
      return b == 17 && r ? char('0' + r - 1) : '2';
    const string local[] = {"x001122", "0x00131", "00x1003", "101x110",
                            "1101x01", "23010x0", "213010x"};
    return local[a == 17 ? 5 : r][b == 17 ? 5 + s : s];
  }
  bool first = hits.count({a, b}),
       second = hits.count(minmax(6 * a % 17, 6 * b % 17));
  if (large) {
    if (r == s && ((r == 0 && first) || (r == 1 && second)))
      return '0';
    if (r == s && r == 2 && second)
      return '1';
  } else if (r == s && ((r == 1 && first) || (r == 2 && second)))
    return '2';
  int d = min(b - a, 17 + a - b);
  return char((large ? '2' : '0') + ((d & (d - 1)) != 0));
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  string id = argv[1], p;
  int n;
  if (id == "j58" || id == "j67")
    n = 66;
  else if (id == "k8")
    n = 70;
  else if (id == "k9")
    n = 75;
  else if (id == "square")
    n = 52;
  else if (id == "double")
    n = 87;
  else if (id == "pair") {
    n = 19;
    p = "x122020110011020221";
  } else if (id == "triple") {
    n = 31;
    p = "x002012201112120021211102210200";
  } else
    return 2;
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < n; j++)
      cout << (i == j                 ? 'x'
               : !p.empty()           ? p[(j + n - i) % n]
               : (n == 52 || n == 87) ? product(n == 87, i, j)
                                      : extension(id, i, j));
    cout << '\n';
  }
}
