# Erdős #352: an explicit constant and an independent check of the HumanFIA proof

**Prior solution.** [Erdős #352](https://www.erdosproblems.com/352) was resolved affirmatively by the [HumanFIA Lean 4 development](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos/erdos_352-lean4.35.0-rc3), whose copyright notice credits Ziyang Qin. That work came first. What this directory adds is a paper reconstruction of the argument with an explicit constant, a bridge from the HumanFIA theorem to the literal quantifiers of the problem, and an independent kernel re-check of the whole development.

## The explicit bound

The [nine-page proof](PROOF.pdf) gives, for every Lebesgue measurable $A\subset\mathbb R^2$ and every $a>0$,

$$
\text{no triangle of area }a\text{ with vertices in }A
\quad\Longrightarrow\quad |A|\le 2400\cdot 2^{600}a,
$$

so $c=2^{614}$ suffices for the non-strict unit-area question. No optimality is claimed. The open disk of area $4\pi/\sqrt{27}$ shows the threshold cannot be that value under a non-strict size hypothesis.

A pair of points determines a parallel line on which **every** point would complete a triangle of the forbidden area, so for an avoiding set that line must be empty. Sections 1–2 turn pair counts into a shifted line integral over empty lines and reduce the global bound to an energy estimate for two separated strips. Sections 3–4 use oscillation in the reciprocal separation and localize with quadratic weights to sum the high frequencies. Section 5 handles low frequencies through the vanishing of the original line integrals. The energies sum over all strip scales, which makes the bound independent of diameter and of the number of components. Section 6 covers unbounded sets, the open disk, and Koizumi's lattice model including repeated sites.

[PROOF.tex](PROOF.tex) is the full source. The [fixed-vertex calculation](pinned/determinant.md), [geometric reduction](geometric/global.md), [alternative low-frequency estimates](geometric/coarse.md) and [oscillation calculation](pinned/oscillation.md) are supporting notes; the PDF stands on its own with one consistent set of constants.

## Formal verification

[Literal352.lean](formal/Literal352.lean) states the problem with real coordinate pairs, completed Lebesgue measurability, a non-strict comparison $\ge c$, actual membership and $|\det|/2=1$, and derives it from HumanFIA's [general avoidance theorem](https://github.com/humanfia/math/blob/c037b16badc8e16c837b85910d387ff23b7449fc/erdos/erdos_352-lean4.35.0-rc3/Erdos352/Geometry/Euclidean/Triangle/PrescribedArea.lean). Lean proves the existence of a finite constant; the value $2^{614}$ comes from the paper and has no Lean certification here.

**Status of the evidence.** The author reports that the axiom report lists only `propext`, `Classical.choice` and `Quot.sound`, that a kernel replay covered all 109 project modules and the bridge, and that [Nanoda](formal/nanoda.sh), an independent Rust kernel, checked 61,371 declarations exported for the bridge under the same three axioms. The three transcripts (`formal/literal.log`, `formal/replay.log`, `formal/nanoda.log`) are **not committed**, and no CI job in this repository builds `Literal352.lean` (`lean.yml` builds only the `lean/` package), so these figures are not reproducible from the repository alone; `bash formal/check.sh` regenerates the transcripts (it needs network access to clone the pinned HumanFIA project, its Lean toolchain and Nanoda). The sources contain no proof placeholders. The [review notes](formal/REVIEW.md) record the trust assumptions.

The HumanFIA project is not copied here. `bash formal/check.sh` clones it at commit `c037b16badc8e16c837b85910d387ff23b7449fc` (or uses `HUMANFIA_DIR`), checks all 114 source blobs against [logs/upstream.sha256](logs/upstream.sha256), builds with its pinned Lean 4.35.0-rc3 toolchain, and reruns both replays.

## Arithmetic checks

```sh
python3 -I -B verify.py
python3 -I -B pinned/oracle.py
python3 -I -B audit.py
```

[verify.py](verify.py) clears denominators, checks the geometric and analytic constants in [bounds.json](bounds.json), and bounds the differentiated multipliers by a Taylor coefficient majorant. [pinned/oracle.py](pinned/oracle.py) shares no code with it and uses rational arithmetic, expanded polynomials and enumerated product-rule terms. [audit.py](audit.py) runs both as black boxes in the modes `-I -B`, `-I -O -B` and `-I -B -W error`; each verifier rejects 70 distinct controls (35 internal zero substitutions and 35 external nonzero parameter changes), with byte-identical output and diagnostics across modes ([log](logs/audit.log)). These check finite algebra and estimates only. The integral identities, inequalities and limit passages are argued in the paper.
