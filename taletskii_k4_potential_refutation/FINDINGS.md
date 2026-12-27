# k = 4 Taletskii: potential bound refuted, connected inequality not resolved

**Phi <= 1 is false for connected graphs, even with degrees only 1 and 4.** Smallest witness found:
n = 61, E = 119, S = -6, D4 = 16270169344, i = 46017455680, D4^4 * 2^6 > i^4, Phi = 1.0000666...
Not proved least. Exhaustive checks give only n >= 10 for any connected example other than K6.

**Infinite family.** H_r is connected with degrees {1,4}, n = 74r+70, S = -6(r+1).
Proved: Phi(H_r) > (100137/100000)^(r+1) for all r >= 0. The exact limiting factor is 1.0013737...

**D4 > i at S <= 0.**
- Connected: none found, NOT RESOLVED here. None exists for n <= 9.
- Connected 4-regular graphs have S = 0 and D4/i = 1 exactly (K5: 6/6). The largest nonregular ratio in the
  displayed table occurs at n = 108, with D4/i = 0.957061105... Longer chains give strictly larger ratios
  through m = 40 and converge to 0.957061108682... < 1.
- Disconnected: K6 + K2 has S = 0, D4 = 22 > 21 = i. It is the only such graph with n <= 9.
- The published conjecture assumes no connectivity, so it is false for every k >= 4 (K_{k+2} + K_2).
- Connected graphs also fail for every k >= 5. For k = 5 we give one with n = 10, D5 = 37 > 35.

**Cliques.** Phi(K_n) > 1 only for n = 6, = 1 for n = 1, 5, < 1 otherwise (proved for all n).
Degrees >= 7: no new obstruction found, no proof. Average degree >= 8 gives Phi < 1 (proved).

**What holds.** Max degree <= 4: D4 <= (5/4)^(S/2) i. Degrees {1,4}, n1 leaves: D4 <= (1241/1970)^n1 i.
Repaired conjecture, unproved: D4^6 <= (14/5)^S i^6 for connected G != K6. True for n <= 9.
Any such base q must lie in [425/157, beta], beta = ((22799+2187*sqrt(429))/(10306+1458*sqrt(429)))^2 = 2.8264811342...
beta is the limit of i/D4 over a chain of connected {1,4} graphs. The one with n = 78 alone gives q <= 147972374723/52352153564 = 2.82648114068...
Phi <= 1 is base 2^(3/2) = 2.8284..., outside the window.

**Checks.** Evaluated assertions: 29607 mathematical (82 sites), 296 document (24 sites), 3 source, 17 fault controls.
The first number counts evaluations, not different theorems. Three modes: exit 0, empty stderr, identical stdout, SHA-256
`14a9d9c3850c67bbea2de5eff8186a934a064a3e9ec7efa9dcef6331c16792d7`
The adjacency table is read from the proof text. The n = 9 run and the local searches are outside the verifier and the
checksums (`r2/`, `explore/`).

**Novelty and scope.** K_{k+2} + K_2 is in M. A. Jalil's public GitHub repository. Connected k >= 5 examples are reported in
Foundation-0/math0 PR 354. A brief search found no earlier connected Phi > 1 example besides K6. No priority is claimed.
The companion note on degrees {4,5,6} is separate and not used. Not refereed or formalized.
