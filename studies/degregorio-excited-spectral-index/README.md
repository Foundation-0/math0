# Conditional residue-count formula for De Gregorio excited states

This study checks rational arithmetic and finite interval bounds relevant to a proposed spectral count for the periodic De Gregorio equation linearised at `-sin(nx)` for integers `n >= 2`. It does not establish the spectral index of the PDE. The counts below are conditional. No proof or verified citation for the analytic reduction is supplied here.

## Proposed interpretation (unproved analytic assumptions)

The proposed reduction assumes the linearisation couples Fourier frequencies that differ by `n`. Group them by their remainder `r` modulo `n` and write `x = r/n`. Assume exactly one real growing eigenvalue per non-zero remainder, no growing modes in the zero class, and no other contributions to the unstable dimension. Under these assumptions this gives the `H^(3/2)` index `n - 1`.

For a mode with growth rate `lambda`, assume the Fourier decay is comparable to `j^(-2-lambda)` along each tail. Its squared `H^2` norm therefore has the same convergence test as `sum j^(-2*lambda)`. The mode qualifies only when `lambda > 1/2`. At equality the sum diverges.

Assume furthermore that the growth-rate test is equivalent to the strict cutoff, which keeps `theta_* < x < 1 - theta_*`. Each end loses `floor(n*theta_*)` classes, including the boundary when `n*theta_*` is an integer. The conditional number of surviving residues (and hence the proposed dimension under those assumptions) is then `n - 1 - 2*floor(n*theta_*)`.

| n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| Conditional H^(3/2) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| Conditional H^2 | 1 | 2 | 3 | 2 | 3 | 4 | 5 | 6 |

## What the proofs cover

`DeGregorioSpectralIndex.lean` imports only `Init`. It proves the rational identities, inequalities and residue counts. The spectral interpretation assumes the reduction to the infinite tails, the count of eigenvalues in each class and the decay law above. The convergence and continuity arguments for the infinite recurrence also lie outside Lean. Neither a uniqueness/existence theorem for the growing eigenvalues nor a proof connecting the determinant sign to the infinite-dimensional operator is provided. In particular `index_two` and `small_dimensions` take the floor/bound behavior of the abstract predicate `beyond` as a hypothesis; they do not prove what this predicate means spectrally.

For `s = |k|/n`, the weight `w(s) = (s-1)^2*(s+1)` cancels the two contributions from each neighbouring pair on a tail. The proofs `skew_weight` and `energy_identity` give this cancellation. The central link remains. The proof `axis_negative` gives the sign of the normalised determinant on the imaginary axis under the stated bounds on the tail ratios.

At growth rate `1/2`, define the finite recurrence and its determinant by

```text
C(s)       = (s-1)^2*(s+2)/(s+1)
h_0(s)     = 1
h_{k+1}(s) = 1 + C(s)/h_k(s+1)
F_k(x)     = h_k(x)*h_k(1-x) - 2 - x*(1-x)
```

On the tail, put `r = h_k(s+1)` and `v = h_k'(s+1)`. The quotient rule gives `h_{k+1}'(s) = C'(s)/r - C(s)*v/r^2`. Since `r >= 1`, `v >= 0` and both `C` and `C'` are non-negative there, the derivative is at most `C'(s)`. The theorem `Recurrence.transverse` bounds the resulting `F_k'` by `-649/1250` on `[0, 3/10]` for every `k >= 1` at rational inputs.

## Finite arithmetic and conditional location of the cutoff

If the finite recurrences converge to continuous limits `h` and `F`, and the analytic derivative and spectral estimates hold, then the proposed spectral test is `lambda > 1/2` iff `F(x) < 0`. Integrating the slope bound before taking the limit would give strict decrease up to `3/10`. If the lower bound `lambda^2 > 5*x*(1-x)/4` holds on `[3/10, 1/2]`, it places the mode above the threshold there. Reflection would give the other half. These implications require the analytic premises above.

For `s >= 4`, set `H_+(s) = (P(s)/32768 + 32)/s^8` and `H_-(s) = (P(s)/32768 - 32)/s^8`. The first ten Laurent coefficients determine `P`. Python derives 16 coefficients and Lean checks the expansion through order 16 in `1/s`, including the leading term of `h(s)/s`.

After clearing the positive denominators and substituting `s = 4+t`, both signed residuals have positive coefficients in degrees 0 to 8 and zero coefficients in degrees 9 to 18. This gives

```text
1 < H_-(s)
(H_-(s) - 1) * H_+(s+1) < C(s) < (H_+(s) - 1) * H_-(s+1).
```

The backward step reverses order. The inequalities in `Barrier.barriers` therefore carry the interval at `s+1` into the interval at `s`. For a positive solution with `h(s)/s -> 1`, the proposed tail argument uses nonexpansion of logarithmic distances and the common leading term of the barriers. Existence, convergence of the finite recurrence, and applicability of this argument to the spectral problem remain unproved here.

Starting with the supplied barrier intervals at depth 128 gives the following bounds. Lean checks integer products after clearing denominators in `Cutoff.lower_sign` and `Cutoff.upper_sign`. Python propagates fractions directly.

| x | Lower bound for 10^21 F(x) | Upper bound |
|---|---:|---:|
| 222056183900900592 / 10^18 | 319 | 324 |
| 222056183900900593 / 10^18 | -2756 | -2751 |

Conditional on these intervals enclosing the continuous limit and the strict cutoff premises, the change of sign places the unique crossing in `0.222056183900900592 < theta_* < 0.222056183900900593`. If both endpoints give the same floor after multiplication by `n`, `Cutoff.enclosed_indices` determines the count. Otherwise the interval may need refinement.

At `x = 2/9`, stopping after one step with terminal value 1 gives the wrong sign. The verifier checks this case and tests every non-zero residue for `2 <= n <= 9`.

Independent reviewer numerical Fourier truncations at |j| <= 600 or 1200 supported the sampled growth-rate crossing between x=0.222 and x=0.2222. These numerical observations are not a proof and are not part of the committed replay.

## Reproduce the checks

Run these commands from this directory with Lean 4.37.1 and Python 3. The verifier uses only the standard library. The temporary directory keeps the compiled module separate from the sources.

```sh
set -eu
out=$(mktemp -d)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
lean -DwarningAsError=true -o "$out/DeGregorioSpectralIndex.olean" DeGregorioSpectralIndex.lean
LEAN_PATH="$out" leanchecker --fresh DeGregorioSpectralIndex
awk '
  BEGIN { print "import DeGregorioSpectralIndex" }
  /^namespace / { ns[++depth] = $2 "." }
  /^end / { depth-- }
  /^(theorem|lemma) / {
    printf "#print axioms "
    for (i = 1; i <= depth; i++) printf "%s", ns[i]
    print $2
  }
' DeGregorioSpectralIndex.lean > "$out/Audit.lean"
LEAN_PATH="$out" lean -DwarningAsError=true "$out/Audit.lean"
python3 -I -B verify_degregorio_index.py > "$out/plain"
python3 -I -O -B verify_degregorio_index.py > "$out/optimised"
python3 -I -B -W error verify_degregorio_index.py > "$out/warnings"
cmp "$out/plain" "$out/optimised"
cmp "$out/plain" "$out/warnings"
cat "$out/plain"
sha256sum -c SHA256SUMS.txt
```
