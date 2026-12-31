// Input fields are external parameters. The file contains only the marks.
#include <charconv>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
bool check(int n, int k, int bound, const char *path) {
  if (n < 1 || n > 25 || k < 5 || k > 9 || bound < 1 || bound > 1000)
    return false;
  ifstream in(path, ios::binary);
  vector<int> row(k + 1);
  vector<int> owner(bound + 1, -1);
  int total = 0, count = 0;
  for (int i = 0; i < n; i++) {
    for (int j = 0; j <= k; j++) {
      string s;
      int c;
      while ((c = in.get()) >= '0' && c <= '9') {
        if (s.size() == 4)
          return false;
        s.push_back(char(c));
      }
      if (s.empty() || (s.size() > 1 && s[0] == '0') ||
          c != (j == k ? '\n' : ' '))
        return false;
      auto result = from_chars(s.data(), s.data() + s.size(), row[j]);
      if (result.ec != errc{} || row[j] > bound || (!j && row[j] != 0))
        return false;
      for (int h = 0; h < j; h++) {
        int d = row[j] - row[h];
        if (d <= 0 || owner[d] != -1)
          return false;
        owner[d] = i;
        ++count;
      }
    }
    total += row.back();
  }
  if (in.get() != EOF || in.bad() || owner[bound] < 0 ||
      count != n * k * (k + 1) / 2)
    return false;
  cout << n << ' ' << k << ' ' << bound << ' ' << total << ' ' << count;
  for (int d = 1; d <= bound; d++)
    if (owner[d] < 0)
      cout << ' ' << d;
  cout << '\n';
  return true;
}
int main(int argc, char **argv) {
  if (argc < 5 || (argc - 1) % 4 != 0)
    return 2;
  int rc = 0;
  for (int a = 1; a < argc; a += 4) {
    if (!check(atoi(argv[a]), atoi(argv[a + 1]), atoi(argv[a + 2]),
               argv[a + 3])) {
      cout << "INVALID\n";
      rc = 1;
    }
  }
  return rc;
}
