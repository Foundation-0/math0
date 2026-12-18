# Lean companion to problem 850

Run `timeout -k 5 710 bash replay.sh` from this directory. The package uses Lean 4.37.1 with only `Init`. The script builds the module, prints axiom dependencies and replays the compiled module in a fresh kernel. It records return codes in [version.log](version.log), [build.log](build.log), [axioms.log](axioms.log) and [checker.log](checker.log).

In [Erdos850.lean](Erdos850.lean), `Prime p` means that \(p>1\) and that its only positive divisors are 1 and \(p\). The predicate `Triple a b` requires \(0<a<b\) and matching sets of prime divisors at shifts 0, 1 and 2. `Jump a b i t` means that some prime has multiplicities \(k\ge1\) in \(a+i\) and at least \(tk+1\) in \(b+i\).

* `Triple.valuation_jump` proves a jump with \(t=3\) at some shift. The underlying `cubic_exclusion` works for any \(0<a<b\) and proves that at some shift \(b+i\nmid(a+i)^3\).
* `Triple.two_jumps` proves jumps with \(t=2\) at two distinct shifts. The supporting lemmas `adjacent_exclusion` and `Triple.endpoints_exclusion` treat adjacent shifts and opposite endpoints separately.
* `G_product`, `lcm_dvd_gap` and `Triple.gcd_and_power` give the gap divisibilities and the power condition on all columns.
* `rad_dvd_iff` characterizes the radical, defined as the least common multiple of the prime divisors. `Triple.rad_dvd_gap` and `Triple.rad_lt` prove that the radical of \(b(b+1)(b+2)\) divides \(b-a\) and is strictly smaller than \(b\).
* `Triple.below_threshold` is an implication for an arbitrary threshold \(B\). It takes as a hypothesis that \(n\le\operatorname{rad}(n(n+1)(n+2))\) whenever \(n\ge B\). No such bound is proved here.

These results give necessary conditions. The formalization leaves the existence question open.
