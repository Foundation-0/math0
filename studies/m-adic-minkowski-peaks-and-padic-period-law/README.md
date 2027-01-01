# Kernel-lattice bridge, independent m-adic peak formalization and odd-prime p-adic period law

**Status:** Lean proofs checked by the Lean 4.36.0 kernel (`leanchecker`), Python oracle exact
(integer arithmetic only); CI replays both on every change. Not peer reviewed; no external
human review has been done.

This directory contains a self-contained Lean 4.36.0 formalization, written against pure
`Init` with no imports, together with an independent exact-integer Python verifier. The Lean
development has two modules:

- **`MinkowskiPeaks.lean`** defines the interval-weighted Davenport constant
  \(D_q(C_n^R)\), its dual kernel-lattice functional \(\mu(n,R,k)\), and the K-method
  functional \(\lambda_K\). It proves the exact duality bridge between them, an infinite
  \(m\)-adic family attaining Minkowski equality, an all-rank isolated dyadic peak family, a
  universal divisor ceiling, and the rank-two isolated ternary peak at \(n=27\). The Davenport-constant peak statements independently re-formalize results now merged in #274.
- **`PadicPeriodLaw.lean`** formalizes Fermat's little theorem and the exact cycle period of
  odd-prime \(p\)-adic polynomial maps
  \(F(x)=x+p(a_0+c(x-x^p)+pP(x))\) on every coset \(x+p\mathbb{Z}\) modulo \(p^k\), for every
  integer \(c\) and every \(P\in\mathbb{Z}[x]\), with no divisibility hypothesis on \(c\)
  but with the hypothesis \(p\nmid a_0\) (`ha0 : ¬ (p : Int) ∣ a0`). Without it the period
  law fails: the verifier's negative controls reject \(p=3,a_0=3\) and \(p=5,a_0=5\).

`CheckAxioms.lean` audits the logical dependencies of every theorem in both modules.
`verify.py` shares no code with the Lean files and checks the same families exhaustively and
on randomized exact-integer instances.

## File map and theorem counts

| File | Role | Named theorems |
|---|---|---:|
| `MinkowskiPeaks.lean` | Weighted Davenport constants, lattice dual, K-method bridge, peaks | 60 |
| `PadicPeriodLaw.lean` | Fermat, shift law, valuation law, period law, divided differences | 42 |
| `CheckAxioms.lean` | Dependency audit for both modules | — |
| `verify.py` | Independent exact-integer oracle (no floating point) | — |
| `verify_lean.sh` | Warning-as-error build, dependency audit, kernel replay | — |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Lake build configuration (Lean 4.36.0) | — |

The two Lean modules contain **102 named theorem declarations** in total (60 + 42). The
dependency audit scans **494 theorem declarations** in the compiled environments; the
additional entries are Lean-generated auxiliary and equational theorems attached to the
source declarations.

---

## 1. Weighted Davenport constants and the lattice dual

For \(n,R,k,B\in\mathbb{N}\), a matrix \(g=(g_{i,r})\) with \(i<k\), \(r<R\) has a relation
with weights in \([-B,B]\) when there is a nonzero integer vector
\((a_i)_{i<k}\) with \(|a_i|\le B\) and
\(\sum_{i<k} a_i g_{i,r}\equiv 0\pmod n\) for every \(r<R\). In Lean:

```lean
def HasRel (n R k B : Nat) (g : Nat → Nat → Int) : Prop :=
  ∃ a : Nat → Int, (∃ i, i < k ∧ a i ≠ 0) ∧ (∀ i, i < k → (a i).natAbs ≤ B) ∧
    ∀ r, r < R → (n : Int) ∣ wsum k a g r

def AllRel (n R k B : Nat) : Prop := ∀ g, HasRel n R k B g
def MuEq (n R k v : Nat) : Prop := AllRel n R k v ∧ ¬ AllRel n R k (v - 1)
def DLe (n R q k : Nat) : Prop := AllRel n R k (q - 1)
def DEq (n R q D : Nat) : Prop := DLe n R q D ∧ ¬ DLe n R q (D - 1)
```

Thus `DLe n R q k` is \(D_q(C_n^R)\le k\), where weights lie in
\(\{0,\pm1,\ldots,\pm(q-1)\}\), and `MuEq n R k v` is
\(\mu(n,R,k)=\max_A \lambda_\infty(L(A))=v\) for the kernel lattice
\(L(A)=\{a\in\mathbb{Z}^k:Aa\equiv0\pmod n\}\). Exactness and monotonicity lemmas
(`dEq_iff`, `muEq_iff`, `hasRel_mono_B`, `allRel_mono_k`, `allRel_mono_B`) give the
dictionary

```lean
theorem dLe_iff_mu_lt (n R q k v : Nat) (hq : 1 ≤ q) (hv : 1 ≤ v) (h : MuEq n R k v) :
    DLe n R q k ↔ v < q
```

The K-method functional places a vector \(c\in(\mathbb{Z}/n)^k\) at

\[
\lambda_K(c)=\min_{1\le j<n}\max_{i<k}\|j c_i \bmod n\|_\infty,
\qquad
\|x\bmod n\|_\infty=\min(x\bmod n,\;n-x\bmod n).
\]

For \(c_0=1\), the kernel matrix `gOf c` has rows \(a_{r+1}-c_{r+1}a_0\). The formal bridge,
valid for \(B<n\), identifies its shortest vectors with primitive K-method multiples:

```lean
theorem bridge (n R B : Nat) (c : Nat → Nat) (hc : c 0 = 1) (hB : B < n) :
    HasRel n R (R + 1) B (gOf c) ↔ KLe n (R + 1) c B
```

This is the discrete lonely-runner / \(\ell_\infty\)-code duality used below.

Two elementary counting bounds recur throughout the module:

```lean
theorem allRel_of_pow (n R k B : Nat) (hn : 0 < n) (h : n ^ R < (B + 1) ^ k) :
    AllRel n R k B

theorem not_allRel_basis (n R B : Nat) (hB : B < n) : ¬ AllRel n R R B
```

The first is pigeonhole on base-\((B+1)\) expansions modulo \(n^R\); the second uses the
standard basis to force the \(R\times R\) identity matrix to have shortest kernel vector
length \(n\).

## 2. Main theorems in `MinkowskiPeaks.lean`

### Infinite \(m\)-adic Minkowski equality and peaks

For every \(m\ge2\) and \(R\ge0\), the vector \((1,m,m^2,\ldots,m^R)\) attains the exact
kernel-lattice maximum modulo \(m^{R+1}\), and for \(R\ge1\) the weighted Davenport
constant jumps exactly at the modulus \(n=m^{R+1}\):

```lean
theorem madic_mu (m R : Nat) (hm : 2 ≤ m) :
    MuEq (m ^ (R + 1)) R (R + 1) (m ^ R)

theorem madic_lambda (m R : Nat) (hm : 2 ≤ m) :
    KLe (m ^ (R + 1)) (R + 1) (fun i => m ^ i) (m ^ R) ∧
      ¬ KLe (m ^ (R + 1)) (R + 1) (fun i => m ^ i) (m ^ R - 1)

theorem madic_pre (m R : Nat) (hm : 2 ≤ m) (hR : 1 ≤ R) :
    DEq (m ^ (R + 1) - 1) R (m ^ R) (R + 1)

theorem madic_peak (m R : Nat) (hm : 2 ≤ m) (hR : 1 ≤ R) :
    DEq (m ^ (R + 1)) R (m ^ R) (R + 2)
```

These are exact Minkowski-equality instances, \(q^{R+1}=n^R\) with \(q=m^R\) and
\(n=m^{R+1}\). The upper bound at the peak comes from the pigeonhole inequality
\((m^{R+1})^R < (m^R+1)^{R+1}\), while the lower bound at the peak comes from the K-method
witness \(c=(1,m,\ldots,m^R)\) (equivalently, the kernel matrix of
\(a_{r+1}=m a_r\pmod{m^{R+1}}\)); the pre-peak value \(R+1\) at \(n-1\) is the basis lower
bound against the pigeonhole upper bound. Hence
\(D_{m^R}(C_{m^{R+1}}^R)=R+2\) while \(D_{m^R}(C_{m^{R+1}-1}^R)=R+1\).

### Universal divisor ceiling

If \(d\mid n\) and \(d\ge2\), the multiple \(j=n/d\) bounds every vector immediately:

```lean
theorem kle_divisor (n d k : Nat) (c : Nat → Nat) (hd : 2 ≤ d) (hdn : d ∣ n) (hn : 0 < n) :
    KLe n k c (d / 2 * (n / d))

theorem allRel_divisor (n R d : Nat) (hd : 2 ≤ d) (hdn : d ∣ n) (hn : 0 < n) :
    AllRel n R (R + 1) (d / 2 * (n / d))
```

At \(m=2\) and \(d=2\) the ceiling is sharp: `dyadic_divisor_ceiling_sharp` states
\(\mu(2^{R+1},R,R+1)=2^R=\lfloor2/2\rfloor\cdot2^{R+1}/2\), and `dyadic_ceiling_value`
records the arithmetic identity \(2/2\cdot(2^{R+1}/2)=2^R\).

### Odd-modulus dip and isolated dyadic peaks

The middle-residue lemma excludes only the two middle residues \(\pm h\) modulo
\(2h+1\) and uses pigeonhole on the \(2k\) possible residues of multipliers:

```lean
theorem allRel_odd_dip (h R k : Nat) (hRk : R < k) (hkh : k < h) :
    AllRel (2 * h + 1) R k (h - 1)
```

Combining it with the basis lower bound and \(R+1<2^R\) for \(R\ge2\) gives the post-peak
dip and the full isolated dyadic peak:

```lean
theorem dyadic_dip (R : Nat) (hR : 2 ≤ R) :
    DEq (2 ^ (R + 1) + 1) R (2 ^ R) (R + 1)

theorem dyadic_isolated_peak (R : Nat) (hR : 2 ≤ R) :
    DEq (2 ^ (R + 1) - 1) R (2 ^ R) (R + 1) ∧
      DEq (2 ^ (R + 1)) R (2 ^ R) (R + 2) ∧
      DEq (2 ^ (R + 1) + 1) R (2 ^ R) (R + 1)
```

Thus for every rank \(R\ge2\),

\[
\bigl(D_{2^R}(C_{2^{R+1}-1}^R),\;D_{2^R}(C_{2^{R+1}}^R),\;D_{2^R}(C_{2^{R+1}+1}^R)\bigr)
=(R+1,\;R+2,\;R+1).
\]

### The ternary rank-two peak at \(n=27\)

The modulus \(27=3^3\) is the \(m=3,R=2\) instance of `madic_mu`, with the adjacent values
computed by pigeonhole and two finite kernel-checked certificates (`cert4` and `cert28`,
discharged by `decide +kernel`):

```lean
theorem ternary_mu : MuEq 26 2 3 8 ∧ MuEq 27 2 3 9 ∧ MuEq 28 2 3 8

theorem ternary_isolated_peak : DEq 26 2 9 3 ∧ DEq 27 2 9 4 ∧ DEq 28 2 9 3
```

The witnesses `c26 = (1,23,17)` modulo \(26\) and `c28 = (1,25,18)` modulo \(28\) have
\(\lambda_K=8\), showing non-containment below the peak (`c26_lambda`, `c28_lambda`). For
\(n=28=4\cdot7\), the proof of `allRel_28` glues a mod-\(4\) kernel vector with an odd
coordinate to a mod-\(7\) kernel vector using coefficients \(21=3\cdot7\) and \(8=2\cdot4\).
Consequently

\[
\bigl(D_9(C_{26}^2),\;D_9(C_{27}^2),\;D_9(C_{28}^2)\bigr)=(3,4,3).
\]

## 3. Main theorems in `PadicPeriodLaw.lean`

For an integer polynomial \(P\) (encoded as a list of coefficients from the constant term
upward via `peval`), an odd prime \(p\), and integers \(a_0,c\), define

\[
F(x)=x+p\bigl(a_0+c(x-x^p)+pP(x)\bigr),\qquad
G(x)=a_0+c(x-x^p).
\]

The module proves Fermat's little theorem from the binomial theorem and
\(p\mid\binom pi\) for \(0<i<p\):

```lean
theorem fermat (p : Nat) (hp : IsPrime p) (x : Int) : (p : Int) ∣ x ^ p - x
```

The second-order expansion of iterates yields the exact shift law for every \(k\ge0\):

```lean
theorem shift_law (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (a0 c : Int) (P : List Int) :
    ∀ k : Nat, ∀ x : Int,
      (p : Int) ^ (k + 2) ∣ iter (F p a0 c P) (p ^ k) x - x -
        (p : Int) ^ (k + 1) * a0
```

When \(p\nmid a_0\), this determines the \(p\)-adic valuation of every displacement:

```lean
theorem orbit_valuation (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (a0 c : Int) (P : List Int) (ha0 : ¬ (p : Int) ∣ a0)
    (j u : Nat) (hu : ¬ p ∣ u) (x : Int) :
    (p : Int) ^ (j + 1) ∣ iter (F p a0 c P) (p ^ j * u) x - x ∧
      ¬ (p : Int) ^ (j + 2) ∣ iter (F p a0 c P) (p ^ j * u) x - x
```

The exact period and single-cycle conclusions are packaged as:

```lean
theorem period_exact (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (a0 c : Int) (P : List Int) (ha0 : ¬ (p : Int) ∣ a0)
    (k : Nat) (hk : 1 ≤ k) (x : Int) :
    (p : Int) ^ k ∣ iter (F p a0 c P) (p ^ (k - 1)) x - x ∧
      ∀ t, 0 < t → t < p ^ (k - 1) →
        ¬ (p : Int) ^ k ∣ iter (F p a0 c P) t x - x

theorem coset_cycle (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (a0 c : Int) (P : List Int) (ha0 : ¬ (p : Int) ∣ a0)
    (k : Nat) (hk : 1 ≤ k) (x y : Int) (hxy : (p : Int) ∣ y - x) :
    ∃ t, t < p ^ (k - 1) ∧ (p : Int) ^ k ∣ iter (F p a0 c P) t x - y

theorem period_law (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (a0 c : Int) (P : List Int) (ha0 : ¬ (p : Int) ∣ a0)
    (k : Nat) (hk : 1 ≤ k) (x : Int) :
    (∀ t, (p : Int) ∣ iter (F p a0 c P) t x - x) ∧
    (p : Int) ^ k ∣ iter (F p a0 c P) (p ^ (k - 1)) x - x ∧
    (∀ t, 0 < t → t < p ^ (k - 1) →
      ¬ (p : Int) ^ k ∣ iter (F p a0 c P) t x - x) ∧
    (∀ y, (p : Int) ∣ y - x →
      ∃ t, t < p ^ (k - 1) ∧ (p : Int) ^ k ∣ iter (F p a0 c P) t x - y)
```

In particular, the coset \(x+p\mathbb{Z}\) modulo \(p^k\) is a single \(F\)-cycle of length
exactly \(p^{k-1}\), with **no hypothesis on \(c\)**; the case \(p\mid c\) is included.
The key point is that \(x-x^p\equiv0\pmod p\) by `fermat`, so
\(F(x)\equiv x+pa_0\pmod{p^2}\) (`F_mod_p2`) and the \(p\)-fold increment is governed by
\(a_0\) alone. The divided-difference and increment laws make the role of \(p\nmid c\)
explicit:

```lean
theorem F_increment (p : Nat) (hp : 1 ≤ p) (a0 c : Int) (P : List Int) (x h : Int) :
    (p : Int) * h ∣ F p a0 c P (x + h) - F p a0 c P x - h

theorem G_increment (p : Nat) (hp : 1 ≤ p) (a0 c y h : Int) (hph : (p : Int) ∣ h) :
    (p : Int) * h ∣ G p a0 c (y + h) - G p a0 c y - c * h

theorem G_increment_unit_iff (p : Nat) (hp : 1 ≤ p) (a0 c y h : Int)
    (hph : (p : Int) ∣ h) (hh : h ≠ 0) :
    (p : Int) * h ∣ G p a0 c (y + h) - G p a0 c y ↔ (p : Int) ∣ c
```

Thus \((G(y+h)-G(y))/h\equiv c\pmod p\) for \(p\mid h\), and the divided difference is a
\(p\)-adic unit exactly when \(p\nmid c\). That condition is relevant to sharp
determinant/Vandermonde valuations, but it plays no role in `period_law`.

---

## 4. Verification

Run the Lean verification from this directory:

```sh
./verify_lean.sh
```

The script checks the sources for unfinished proofs and disallowed declarations, compiles
both modules with warnings treated as errors (`lean -DwarningAsError=true`), builds the
Lake targets, runs the dependency audit `CheckAxioms.lean`, and replays both modules in the
Lean kernel with `leanchecker -v` and `leanchecker --fresh`. The run completed with exit
code 0:

- `lake build`: **Build completed successfully (7 jobs)**.
- `CheckAxioms.lean`: **494 theorem declarations checked**; every dependency lies in
  `[propext, Classical.choice, Quot.sound]`, with no unexpected dependency.
- `leanchecker -v MinkowskiPeaks` and `leanchecker --fresh MinkowskiPeaks`: passed.
- `leanchecker -v PadicPeriodLaw` and `leanchecker --fresh PadicPeriodLaw`: passed.
- The finite certificates `cert4` and `cert28` are checked by kernel reduction inside Lean
  (`decide +kernel`), not by an external or non-kernel decision procedure.

The Python verifier uses only exact integer arithmetic (no floating-point operations) and
raises `ValueError` on every failed check. Three-mode parity was verified with:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify.py > mp_o1.txt
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify.py > mp_o2.txt
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify.py > mp_o3.txt
sha256sum mp_o1.txt mp_o2.txt mp_o3.txt
```

All three runs exited with code 0 and produced byte-identical output with SHA-256

```text
4913ffac350cccafd6b1c63d1aaebdbebe31b2db3c3924be6c9f2ad0b65eb27d
```

The verifier's final line is `ALL CHECKS PASSED: 932152`. Exact oracle counts:

- **Part A — Minkowski peaks:**
  - 328 K-method/lattice bridge cases for \(c=(1,\ldots)\), \(n\le9\), \(k\le3\).
  - Full-matrix enumeration agrees with the K-method for \(R=1,n\le12\), \(R=2,n\le5\),
    and \(R=3,n=2\).
  - 28 \((m,R)\) instances of \(\lambda_K(1,m,\ldots,m^R)=m^R\) and 88 power-inequality
    quadruples (Minkowski equality, pigeonhole upper bounds, pre-peak bound, basis bound).
  - 8 brute-force kernel cases confirming no relation below \(m^R\) and one at \(m^R\) for
    \(m^{R+1}\le64\).
  - Complete rank-two table \(\mu(n,2,3)\) for \(n=2,\ldots,36\); strict drops occur only at
    \((9,4\to3)\) and \((28,9\to8)\).
  - 135,114 vector checks of the divisor ceiling for all \(c\in(\mathbb{Z}/n)^3\),
    \(n\le20\), together with ceiling checks against the rank-two table.
  - Exact dyadic \(\mu\) triples (not the \(D\) triples; the proved \(D\) triple is
    \((R+1,R+2,R+1)\), e.g. \((4,5,4)\) for \(R=3\) and \((5,6,5)\) for \(R=4\)) for
    \(R=2,3,4\): \((3,4,3)\), \((5,8,7)\), \((13,16,11)\), plus
    \(R+1<2^R\) and post-peak pigeonhole inequalities for \(R=2,\ldots,63\).
  - Ternary peak: 4,096 mod-4 matrices, 19,152 primitive mod-28 vectors, and 400 random
    \(2\times3\) matrices modulo 28 (seed 2627); all pass.
  - 7 negative controls rejected (including non-primitive vectors and tampered table).
- **Part B — Odd-prime period law:**
  - 505 Fermat checks for \(p\in\{3,5,7,11,13\}\), \(|x|\le50\).
  - 462 parameterized maps verifying single \(p^{k-1}\)-cycles on every coset, including
    \(c\in\{0,1,p,2p,p^2,-p\}\) and random \(c\) (seed 3003).
  - 9,198 shift-law instances and valuation-law checks
    \(v_p(F^{[t]}(x)-x)=1+v_p(t)\) over tested orbits.
  - 600 random difference-quotient and divided-difference cases.
  - 5 negative controls rejected (including \(p\mid a_0\), a squared prefactor,
    \(p=2\), and the composite modulus \(9\)).
- Total: **932,152 checks passed**, with zero failures.

---

## 5. Scope and novelty accounting

**N0 (mathematical background and ingredients).** The underlying tools are classical:
pigeonhole on base expansions, the basis lower bound for modular kernel lattices, the
Minkowski-equality count \(q^{R+1}=n^R\), the dual \(\ell_\infty\)-code formulation of
weighted zero-sum relations (as studied in the \(\ell_\infty\)-code literature of
Qureshi–Costa and Campello et al.; references below), the discrete lonely-runner/K-method viewpoint, and
Fermat's little theorem with binomial expansion in the \(p\)-adic setting. Anashin's theory
of ergodic compatible maps on \(\mathbb{Z}_p\) provides the broader context for cycle
structure of polynomial maps modulo \(p^k\); the proof here is elementary and narrower,
using Taylor-style second-order expansions and the exact shift law rather than general
ergodicity criteria. Fermat's little theorem is both the historical model and the
formalized engine of the mod-\(p^2\) reduction in Part B.

**N1 (scope of contribution).** The distinct work in this directory is the pure-`Init` formalization of the \(\mu\)/\(\lambda_K\) kernel-lattice bridge, the explicit \(\mu\) values (including the all-parameter \(m\)-adic equality and ternary triple \((8,9,8)\)), the universal divisor ceiling and odd-modulus dip, and Part B. The odd-prime period law allows all integer \(c\), including \(p\mid c\), while requiring \(p\nmid a_0\). The \(m\)-adic proof uses a pigeonhole/basis sandwich; the ternary \(\mu\) values use finite kernel-checked certificates. The distinction between the one-point period law and Vandermonde valuation remains relevant to [merged #262](https://github.com/Foundation-0/math0/pull/262). These are distinct contributions relative to the cited repository studies, not claims of worldwide priority.

**Overlap with merged work.** [#251](https://github.com/Foundation-0/math0/pull/251) proves an isolated peak at \(q=(m-1)m^{R-1}\). [#274](https://github.com/Foundation-0/math0/pull/274), now on main in [the cube-tiling study](https://github.com/Foundation-0/math0/tree/d401aac0ba25a0cf941c99a95cd0006e6c45bd8a/studies/davenport-cube-tiling-peak), proves the \(q=m^R\) peak for \(m^R\le n<m^{R+1}\), value \(R+2\) at \(n=m^{R+1}\), and drop at \(n=m^{R+1}+1\) for all \(R\ge2\). Thus the Davenport-constant forms of the m-adic endpoints, all-rank isolated dyadic peaks and rank-two ternary triple \(D_9(C_{26}^2)=3,D_9(C_{27}^2)=4,D_9(C_{28}^2)=3\) in this directory are independent re-formalizations of results already on main, not additional new results. The proofs are retained to support the kernel-lattice bridge and the separate \(\mu\) statements.

No priority claim is made for individual classical ingredients, and the small-case tables
verified by the Python oracle are finite computational evidence complementary to the Lean
proofs. The formalization is deliberately self-contained in pure `Init`, so the proofs
avoid external libraries at the cost of local arithmetic lemmas; this is an engineering
choice, not an additional mathematical hypothesis beyond the displayed statements.

---

## 6. References

- C. Qureshi and S. I. R. Costa, *On Cube Tilings of Tori and Classification of Perfect Codes
  in the Maximum Metric*, [arXiv:1512.05908](https://arxiv.org/abs/1512.05908).
- S. I. R. Costa and A. Campello (with coauthors), *Codes and lattices in the \(\ell_p\)
  metric*. (Bibliographic details beyond title and authors not verified here.)
- V. S. Anashin, work on ergodic theory of compatible maps on \(\mathbb{Z}_p\) (see
  Anashin–Khrennikov, *Applied Algebraic Dynamics*, de Gruyter, 2009).
