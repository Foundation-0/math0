# Formalization handoff · pure Init · Lean 4.37.1

Use [lean_handoff_bundle.json](lean_handoff_bundle.json) alone as the proof input. It is 58,385 bytes, SHA-256 `2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84`. Parse decimal integers losslessly. Some masks exceed 53 bits. Generate closed Lean data, including both lists of gates, without trusting the generator for any mathematical claim. Python replay and segment sizing are complete. Kernel time and RSS have **not been measured**. The requested acceptance limit is below 60 s and below 4 GiB per segment. Split at the indicated boundaries and record the eventual kernel receipts.

## Exact endpoints

For each row instantiate the following statement with **literal** data. `amp n gs x y` means the amplitude from input x to output y of the list gs applied in file order, in the exact cyclotomic ring. Use integer coefficients on 1, ω, ω², ω³ with ω⁴ = −1 and denominator √2 to the power of the H count. Clear denominators using √2 = ω − ω³. The only hypotheses on x and y are x,y < 2ⁿ.

```text
wellFormed n ref ∧ physical n ops ∧
cost n ops = (t,d,c,0) ∧ measurements ops = 0 ∧
(∀ x y : Nat, x < 2^n → y < 2^n → amp n ops x y = amp n ref x y)
```

| index | theorem | n | reference gates | physical gates | t,d,c,extra |
|---:|---|---:|---:|---:|---|
| 0 | prior_adder_exact | 36 | 113 | 348 | 90,25,238,0 |
| 1 | prior_com_exact | 24 | 95 | 312 | 67,27,203,0 |
| 2 | candidate_adder_exact | 36 | 113 | 307 | 79,20,208,0 |
| 3 | candidate_com_exact | 24 | 95 | 229 | 67,16,120,0 |
| 4 | candidate_gf4_exact | 12 | 33 | 221 | 39,4,138,0 |

The submitter's gate lists are `candidates[i].ops`. Use `references[name].ops` independently. Index 0 of each gate is its opcode, remaining entries are the distinct zero-based operands in QC `.v` order. `cx` is control then target. `ccz` means the sign on 111, covering Z and Zd of arity three. Physical lists use only h,x,cx,t,tdg,s,sdg,z. Validate opcode, arity, range, width, order and complete coverage. Initialize all wire clocks at 0. On each gate set **every** incident clock to the maximum incident time plus one for t or tdg, zero increment otherwise. Sum both T signs and every cx separately. Include the entry H in cost and length.

## Suggested proof order

1. Prove the general path expansion by list induction. A Hadamard replaces affine row u by a fresh bit v, adds 4uv mod 8 and contributes a factor 1/√2. For both comparator rows prove equality **after right composition with H on wire 19**, then cancel H². Require the actual first candidate gate to be h 19. `entryLength` is 1 here and 0 elsewhere. In the reference interpreter start with pending frame {19} here, empty elsewhere. H toggles a frame bit. Each CCZ must touch exactly one pending leg, becoming CCX on that leg. All X and CX operands must be outside the frame. Require empty final frame.
2. In the candidate suffix, mask bit i means input i, then the fresh variables in chronological order starting at n. `offset = 2^(n + suffixH)` is the **constant-one bit** of an affine row. XOR it for X. Set initial rows to 2^i. Check every `hadamards` entry [suffix position, wire, incoming row, fresh index], `rotations` entry [suffix position, affine row, weight mod 8] and final `wireRows`. Weights for t,tdg,s,sdg,z are 1,7,2,6,4. `oddRows[i]` packs coefficient i across odd rotations in order, omitting the offset. It is an auxiliary transpose.
3. `poly` contains sorted nonzero [monomial support, coefficient] pairs. Support 0 is the constant. Require uniqueness and degree ≤3. Prove the parity expansion by XOR induction using x⊕y = x+y−2xy. An affine complement contributes 1−ℓ. Check the polynomial by evaluation at all subsets of size 0,1,2,3 in size then lexicographic order. These values determine every coefficient by subtracting proper subsets, with no division. At subset S evaluate mask m by the parity of popcount(m AND (offset OR S)). Sum all weighted rotations and H links, including constants. Compare with the sum of `poly` entries supported in S. For speed, pack the sample values into bit planes. Alternatively check linear and quadratic coefficients directly and compute each triple coefficient by four times the parity of popcount of three intersected `oddRows`. H links have no cubic contribution.
4. Each `eliminate` row [s,y,F] has an opening selector s and closing bit y. Check the complete part containing s is 4s(y⊕XOR F), where F is a list of square-free ANF monomial masks. Only primary variables and **earlier closing bits** may occur in F. Require fresh disjoint pairs covering all H variables, no selector in the output and exact agreement with `residual` on every leftover monomial. The two-path identity is (1 + (−1)^(y⊕XOR F))/2 = [y = XOR F]. After imposing these equalities the residual must vanish **including global phase**. Row 3 has 63 residual terms of weight 4. Substitute closing formulas in reverse order and cancel duplicate monomials. All disappear after the first six substitutions. Other rows have empty residuals.
5. Use the bijection below to keep both sides small. In Boolean ANF use symmetric difference for XOR, bitwise OR of monomial masks for product, [] for zero and [0] for one. Check each `closeANF` by substituting the preceding rows in F, then substitute in all `wireRows`. Separately execute the framed reference on `inputANF`. Both must give `outputANF` on every wire. The largest observed intermediate ANF had 46 terms. The GF row has identity input coordinates. Include the reference CX map on arbitrary incoming c.
6. Compose checked segment propositions via transitivity and list concatenation. Make each result opaque to succeeding reductions. `chunks` uses zero-based half-open intervals, 8 gates per slice, 4 rotations or residual terms, 1 path or output. Candidate gate slices index the suffix. `coefficients` is [number of subsets, maximum batch size 16] with counts 29317,20876,29317,20876,1351. Derive the count from the width and H count. Check gapless partitions including any short final batch. No single reduction needs the entire gate list or all samples.

## Carry bijection and local lemmas

All additions in this paragraph are XOR. A stage [a,b,z,J] uses u = input[a] + invertA, p = u + input[b], previous carry r (initially 0), and correction E = Σ g[j] input[w] over [j,w] in J. Define gᵢ = input[z] + u + (u+r)p + E. For a fresh arbitrary vector X take gᵢ = X[z] and define input[z] = gᵢ + u + (u+r)p + E. All other inputs equal X. This defines `inputANF`. Prove both compositions are identity by forward induction since all j < i, carry positions are distinct, and a,b,w are outside all carry positions. This surjectivity step is essential.

Replace the stages in `keep` by their g values. XOR each p into the corresponding nonempty `sumTargets` slot, then apply `finalX`. In the adder the final slot is 30, never 31. In the comparator only stage 6 is retained and its output is complemented. The three `identities` entries give input variable order and packed truth table, bit i for assignment i in little-endian order.

```text
ab + (a+b)r                 = a + (a+r)(a+b)
ut + r(v+st)                = (u+sr)t + rv
u(q+w) + c(d+p(q+w))        = (u+cp)(q+w) + cd
```

`u14Blocks` includes expanded local circuits, weights and polynomials. Their rotations are relative to the interior between the two H gates. Check identity outgoing linear maps. For selector z, fan/duo/tri give 4z times the XOR of 1/2/3 products. Rel has residue −2ab. Pair has residue −2ab−2cd+4acd. Back and undo negate these residues. The global path check is authoritative for the rescheduled circuits.

## Acceptance guards

Use pure Init reflection with proved soundness. No assumed checker success, unchecked array defaults, truncation, clean-wire hypothesis, postselection, measurement, free output permutation, or equality modulo global phase. Prove both the interpreter connection and all closed checks. Reject altered signs, masks, targets and H counts. A digest identifies data only. Report timing, peak RSS, axiom audit and kernel acceptance separately. The ten-variable rank theorem is already recorded in [math0 #494](https://github.com/Foundation-0/math0/pull/494) and is independent of these five endpoints.
