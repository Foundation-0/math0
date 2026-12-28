# A congruence for double round robins that finish level

Each pair among `n` labelled teams meets twice, once at each venue. A win earns three points, a draw one and a loss zero. Let `a(n)` be the number of ways to assign results so that all teams finish on the same score. This is [OEIS A380592](https://oeis.org/A380592), which starts 1, 3, 27, 1083.

This package proves in Lean 4 that for every prime `p` and every `k ≥ 1`

$$
a(pk) \equiv \begin{cases} 0 \pmod p & \text{if } p \mid (-2)^k-1,\\ a(k) \pmod p & \text{otherwise.}\end{cases}
$$

The proof starts from the definition of `a` as a count of tables. It assumes nothing else.

```lean
theorem prime_congruence (p k : Nat) (hp : Prime p) (hk : 1 ≤ k) :
    a (p * k) % p = if (p : Int) ∣ (-2) ^ k - 1 then 0 else a k % p
```

## Special cases

The statement covers all primes, including two and three.

* For `p = 2` the divisibility never holds, so `a(2k)` and `a(k)` have the same parity.
* For `p = 3` it always holds, so three divides `a(3k)`.
* For `k = 1` and any prime other than three, `a(p)` leaves remainder one.

Both hypotheses are needed. With `k = 0` the formula predicts zero, but `a(0) = 1` because there is one empty table. With the composite number `p = 4` and `k = 1` it predicts one, but `a(4) = 1083` leaves remainder three. Both failures are theorems in the package.

## The definition

A fixture is an ordered pair of distinct teams with the home team first. A table is a function from fixtures to win, draw or loss. A team's score is the sum over opponents of its points at home and away.

The number `a n` is the length of an explicit list that contains each level table on `Fin n` exactly once.

The following checks guard against a wrong or empty definition.

* Lean evaluates `a 1 = 1`, `a 2 = 3` and `a 3 = 27` directly from the definition. The last one visits all 729 tables.
* It obtains `a 4 = 1083` by a proved method that merges equal score distributions.

General theorems cover the counting and the scores.

* The size of a finite type does not depend on the list used to count it.
* A team's score equals the sum of its gains over all fixtures.
* The total score of all teams lies between `2n(n-1)` and `3n(n-1)`. A common score lies between `2(n-1)` and `3(n-1)`.

## How the proof works

Arrange the `pk` teams in `k` blocks of `p` and rotate the teams within one block. A table that changes under this rotation lies on an orbit of exactly `p` tables. Repeating this for each block shows that `a(pk)` is congruent to the number of level tables fixed by all `k` rotations.

In a fixed table all matches from one block to another have the same result, which gives a table on the blocks.

Inside a block the result depends only on the distance around the cycle. If `h` of the `p - 1` distances have a winner, each team takes `2(p-1) + h` points inside its block. Points from other blocks are multiples of `p` and `h` is less than `p`.

The fixed table is therefore level exactly when the block table is level and all blocks have the same `h`.

There are $2^h\binom{p-1}{h}$ patterns with a given `h`. This makes the number of fixed level tables exactly

$$
a(k)\sum_{h=0}^{p-1}\left(2^h\binom{p-1}{h}\right)^k .
$$

This count holds for every block size `p ≥ 1` and every `k ≥ 1`.

When `p` is prime, each binomial coefficient is congruent to $(-1)^h$. The sum becomes geometric with ratio $(-2)^k$. Fermat's little theorem gives its value modulo `p`, which is zero when the ratio is one and one otherwise.

## Files

| File | Contents |
| --- | --- |
| `A380592Congruence/Finite.lean` | Finite types, sizes and sums |
| `A380592Congruence/Orbit.lean` | Counting fixed points modulo a prime |
| `A380592Congruence/Table.lean` | Fixtures, tables, scores and the definition of `a` |
| `A380592Congruence/Block.lean` | Block rotations and the form of fixed tables |
| `A380592Congruence/Pattern.lean` | The exact number of fixed level tables |
| `A380592Congruence/Modular.lean` | Euclid's lemma, Fermat's theorem and the geometric sum |
| `A380592Congruence/Main.lean` | The congruence, its special cases and small values |
| `A380592Congruence/FourTeams.lean` | The value for four teams and the failure for `p = 4` |
| `AxiomAudit.lean` | The axioms used by each main theorem |

## Build and check

The package needs Lean 4.37.1 and no other library. From its directory run

```sh
sha256sum -c SHA256SUMS
lake build --wfail
lake env lean AxiomAudit.lean
lake env leanchecker --fresh A380592Congruence
lake env leanchecker --fresh AxiomAudit
```

The theorems use at most the axioms `propext` and `Quot.sound`. None uses the axiom of choice, `sorry` or compiled evaluation.

## Scope

The package does not prove the larger values listed in the OEIS. It makes no claim that the congruence is new.
