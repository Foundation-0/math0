# Erdős #699

Open. No counterexample was found. The complete row range proved here is \(n\le10^{24}\), with every admissible \(i,j\). The proof uses exact finite computations, Dusart's prime estimates and a published deterministic primality bound. There is no claimed proof for arbitrarily large rows at every index, and no claim of priority.

The [statement and forum audit](evidence.md) gives the precise statement. Call a triple *bad* if \(1\le i<j\le\lfloor n/2\rfloor\) and no prime **at least** \(i\) divides both \(\binom ni,\binom nj\).

## Results and coverage

| Indices | Rows with all columns covered | Proof and output |
|---|---|---|
| Every \(i\) | \(4\le n\le10^9\), plus separate large gaps, intervals and CRT points | [Segmented prime-gap and carry search](gaps/README.md) |
| \(1,2\) | All | Transfer argument below and [Lean](lean/Reduction.lean) |
| \(3\) | \(n\le10^{24}\) or \(v_2(n)\le62\) | [Row reduction and two residue searches](frontier/README.md), [rational approximation](approximation/README.md) |
| \(4,5,6,8\) | \(n<2^{332193}\), including \(n\le10^{100000}\) | [Polynomial divisibility, powers of small primes and CRT](higher/README.md) |
| \(7\) and \(9\) through \(119\) | \(10^9\le n\le10^{24}\) | [Weighted product](tail/README.md), [independent audit](tail/audit/README.md) |
| \(i\ge120\) | \(n\ge10^9\) | [Weighted product and prime estimates](tail/README.md) |

Taking the union of the rows in this table proves the stated all-index bound. In particular the argument covers \(i\ge120\) without any row restriction. A full resolution would need all remaining rows.

## Basic reductions

For a prime \(p\), counting multiples of each \(p^a\) in factorials gives
\[
 v_p\binom nk=\sum_{a\ge1}{\bf1}_{k\bmod p^a>n\bmod p^a}.
\]
Every summand is nonnegative. Thus a failure requires, at **each** eligible prime, at least one of the two columns to satisfy **all** of its no-borrow inequalities. For \(p>i\) the first coefficient has positive valuation exactly when \(n\bmod p<i\). For \(p=i\) prime, the first eligible power is \(p^2\), and the criterion is \(n\bmod p^2<p\). For each of these equivalences the smallest relevant remainder is at most every subsequent remainder. If \(p>j\) is a witness for the first coefficient it automatically divides the second. In particular a prime in \((n-i,n]\) works since \(n-i>j\). The absence of such a prime allows every position at least \(i\) steps after a prime inside a gap, including positions before the gap's last integer.

The identity
\[
 \binom nj\binom ji=\binom ni\binom{n-i}{j-i}
\]
follows by counting nested subsets. Any factor \(d\mid\binom ni\) coprime to \(\binom nj\) then divides \(\binom ji\). In particular if the triple is bad, this holds for the full part \(V\) of \(\binom ni\) supported on primes \(p\ge i\). For \(i=1,2\), this is the entire positive coefficient, greater than \(\binom ji\) by Pascal's recurrence. That proves both cases. A prime greater than \(i\) in the first coefficient alone, as supplied by Sylvester–Schur, leaves the second divisibility to be shown.

## Further restrictions and the unresolved step

Write \(h=v_2(n)\), \(u=n/2^h\). If a bad triple has \(i=3\), then \(h\ge63\), \(3u^4<n\), and \(4096u^4<n\) whenever \(h\le3602\). In addition:

* [Rational separation](approximation/counting.md) leaves at most \(233N^{1/5}\) possible bad cubic rows through \(N\). 
* [Ridout's theorem applied to a cube root](approximation/README.md) implies \(u=o(n^{1/4})\) as bad cubic rows tend to infinity. The proof rules out an infinite family with a fixed cube-free part of the positive integer \(r^2s\) defined in [the reduction](frontier/README.md).
* [Twice-square rows](cubic/README.md) require several distinct residues on each adjacent factor. Every power of two through \(2^{201}\) has been checked at index three. [Further group bounds](cubic/groups.md) restrict how much of \(n-1\) and \((n-2)/2\) can have a common residue.

None of these bounds controls unbounded \(h\) and varying cube-free parts simultaneously. The finite CRT argument at \(4,5,6,8\) has no last possible band proved for unrestricted \(n\). The [research ledger](https://erdosproblems.ai/wiki/research/erdos_699/remaining) reports that the only remaining indices are \(3,4,5,6,8\). For clarity, this work independently covers \(7\) and \(9,\dots,119\) only through the stated finite bound. Even taking all the broader reported exclusions as given leaves the five indices above. Neither conditional finiteness nor ineffective finiteness gives an empty exceptional set.

## Checks and reproducibility

Run commands from this directory. They use 64-bit Linux, GNU C++, GMP, GNU factor and Python 3. Verification of the large ranges proceeds by proved necessary conditions. There is no loop over \(10^{24}\) full rows.

| Command | Scope |
|---|---|
| `bash controls/replay.sh` | Exact prime sets from independent direct gcd and Legendre implementations on 328,350 triples |
| `bash gaps/replay.sh normal warning native` | Full small rows, distant gaps and engineered rows |
| `bash frontier/run.sh` | Cubic range, using the saved untrusted factor hints or regenerating them |
| `bash approximation/replay.sh` | Two exact fraction methods under three compiler settings |
| `bash cubic/replay.sh` | Powers of two and small twice-square rows |
| `bash higher/repeat.sh && bash higher/parity.sh && bash higher/controls.sh` | Four fixed indices, independent verification and controls |
| `bash tail/replay.sh && bash tail/audit/replay.sh && python3 -I -B tail/constants.py` | Remaining indices and elementary constants |
| `bash lean/run.sh` | Lean 4.36.0 against the Mathlib pinned in [../lean-env](../lean-env), overridable via `MATHLIB_PROJECT` |

The Python parity checks use isolated, isolated optimized, and isolated warnings-as-errors modes, with bytecode disabled. The [36 rejected false counterexamples](higher/controls.log) and [48 rejected certificate corruptions](gaps/independently.log) give 84 negative controls. The cubic and fixed-index checks have independent implementations. The small-row C++ interval search is a single search implementation compiled in multiple configurations. The Lean file (its output transcript is not committed, and no CI job builds it) is reported to check the transfer lemma, indices 1 and 2, and the terminal-prime lemma. It does not formalize the computational theorem or the full conjecture.

The compressed factor hints for the cubic range (56 MB) are omitted. `frontier/run.sh` regenerates them with GNU factor, and [frontier/OMITTED.sha256](frontier/OMITTED.sha256) pins the retained copy. The hints are untrusted input: every factor is reverified.
