"""Support permanent ceilings Gamma(S) for m x N 0/1 supports with row weight 8
(rows given by their zero sets, up to column relabelling by first appearance).
Exact integer arithmetic."""
from itertools import combinations
def perm(S, rows, cols):
    if not rows: return 1
    i = rows[0]; tot = 0
    for c in cols:
        if S[i][c]:
            tot += perm(S, rows[1:], [x for x in cols if x != c])
    return tot
def gamma(S, m, N):
    P = {K: perm(S, list(range(m)), list(K)) for K in combinations(range(N), m)}
    best = None
    for J in combinations(range(N), m + 1):
        s = sum(P[tuple(x for x in J if x != j)] for j in J)
        if s and (best is None or s < best): best = s
    return best
def supports(m, N, z):
    # rows = zero-sets of size z, columns labelled by first appearance
    out = []
    def rec(rows, used):
        if len(rows) == m:
            out.append(rows); return
        for Z in combinations(range(min(N, used + z)), z):
            rec(rows + [Z], max(used, max(Z) + 1))
    rec([], 0); return out
def _main():
  import sys
  cases = [(4, 9), (4, 10)]
  if "--full" in sys.argv:  # (4, 11) has 166289 supports and takes about 9 minutes
      cases.append((4, 11))
  for m, N in cases:
      z = N - 8; seen = {}; 
      sups = supports(m, N, z)
      for zs in sups:
          S = [[0 if c in Z else 1 for c in range(N)] for Z in zs]
          g = gamma(S, m, N); seen[g] = seen.get(g, 0) + 1
      print(m, N, "supports", len(sups), "Gamma histogram", dict(sorted(seen.items())))

if __name__ == "__main__":
    _main()
