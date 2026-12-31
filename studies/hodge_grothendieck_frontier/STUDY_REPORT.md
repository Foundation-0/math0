# Hodge-Grothendieck Frontier Study Report

The study follows three ways a coarse invariant can lose information. Exact rational examples expose the loss in Hodge and Jordan algebras. Integral congruences and a bound on K3 fibre pairings explain why some real cone data cannot come from a Calabi-Yau threefold.

## Results

| Topic | Result and scope |
|---|---|
| Hodge positivity | At fixed Hodge filtrations, the two rational forms have inertias (2,2) and (4,0). Definiteness and commutation with the Weil operator give spectral purity for a positive similitude. The bundle checks the witnesses, including failures when either hypothesis is dropped. |
| Extensions | The unipotent examples have identical traces and characteristic polynomials. An exact intertwiner calculation distinguishes the split and nonsplit cases. |
| Albert obstruction | The Glennie identity holds in the free associative envelope. An Albert triple gives `Q_8=-4`, `T(G_8,C)=-12`, and `T(G_8,G_8)=72`, attaining the cited bound. |
| Strike 3 | The 84-entry dataset separates the 20-entry collision pair at 12 entries. At the specified point `p_0`, the dataset has differential rank 28 and adding `dQ_8` gives rank 29. The tensor grid proves evenness of the dataset and oddness of `Q_8` on the three-direction span. |
| Riemann-Roch | On each full Albert lattice, the computed diagonal defect forces `kappa in 6Z`. In `1 <= kappa <= 24` the possibilities are `{6,12,18,24}`. Integral norm then gives the exact condition `c_2 in 12 Lambda^v`. |
| Rank and stabilizers | The explicit rank-one arc has adjoint zero. The cubic Lie algebra and the three tested stabilizers have dimensions 78, 52, 61, 52, with orbit dimensions 26, 17, 26. Two primes give the base rank bound. |
| Seidel data | At `a=7` there are three four-vertex classes up to switching and permutation, and eight on labelled vertices up to switching alone. The triangle-count formula is verified at orders 4 and 5 and on every switching representative at order 6. Diagonal dominance already gives positive definiteness at orders up to 7. |

## The nef arc threshold

Theorem V2.1 restates the nef-arc obstruction already present in [#531, Theorem 4, Steps 4-5](https://github.com/Foundation-0/math0/blob/a56f8f2c37e3de350450836a1ba0194efe8df92e/studies/hodge-motives-corpus-bridge/MANUSCRIPT.md) and its closing scope paragraph. It assumes a smooth simply connected projective complex threefold with trivial canonical bundle and an Albert cubic. It also assumes three independent Cartier classes `f_1,w,q f_2`, with `q>0` and `c_2(q f_2)>0`. Its conclusion excludes rank-one nef classes `f(m)=f_1+m w+m^2 q f_2` for infinitely many integers `m`.

For large `|m|`, positivity of `c_2.f(m)` gives semiampleness by the cited geometric result. The general fibre is K3 because the abelian surface case would give zero. Write `f(m)=k_m g_m` with `g_m` primitive.

If `I` is the index of the three generators in their saturation, then the first coordinate of `I g_m` is the integer `I/k_m`. The K3 fibre bound gives `c_2.f(m)<=24 I`, contrary to quadratic growth.

This is a conditional geometric proof. The bundle verifies the explicit arc identities and the witness with `c_2=12 tr`, for which the pairing is `12(1+m^2)`.

## The finite algebra table

The three rows use `A_alg=A`, with (D) given by the radical of the full intersection pairing. All three have (D). In W1, degree-one Hodge index holds and degree-two Hodge-Riemann fails. In W2, degree-one Hodge index fails. Enriched (C) is automatic given hard Lefschetz and duality.

The W column tests specified maps. W1's map fails multiplication, Lefschetz scaling and purity. W2's map is multiplicative and scales the Lefschetz class, but fails purity. The scalar map `q^k` in degree `k` passes W on each algebra.

A separate calculation in GOOD gives an `L`-stable subalgebra `Q[L,h1*h2]` with a degree-three radical. This refutes the implication from the ambient Lefschetz and Hodge conditions to (D) for every such subalgebra.

## Open questions

- The definitive four-point SDP verdict for `(a,d,n)=(7,30,75)`.
- Whether the full Strike-3 dataset determines `Q_8^2` globally. The exact parity identities settle symmetric pairs in the tested span. The finite companion search evaluates 278 distinct symmetric pairs; all 278 have equal datasets and equal squares.
- Whether an Albert cubic can occur with a nef cone below the arc threshold.

The manuscript's source map distinguishes the merged antecedents A-C from unidentified working reports E/F and links the concrete in-bundle examples. The manuscript records the cited spectrum enumeration and subset argument for the 75-line obstruction, the normalized spin-1 bound, and the geometric inputs to V2.1.

## Certification record

The verifier reports 41 checks, 5,691 items, and 23 groups. An item is an explicit mathematical comparison, possibly of an entire matrix or vector. Toolkit guards, artifact output checks, file seals and prose binding are outside the item count.

The suite runs 12 mathematical mutants, 2 prose mutations, 12 fresh-write refusals, and a pristine-copy control. A math mutation counts as killed only when the expected named comparison fails. The read-only seal test also corrupts a certificate inside a temporary copy and checks the reason for refusal.

The oracle independently derives 33 of 35 certificate values and compares the two stabilizer values to references. The stabilizer companion computes those entries from exact kernel and rank calculations. The runner records mode parity, including companion stdout, in `R4_RECEIPT.json`. The checksums seal the delivered files. [Verification commands](README.md)
