# Exact mixed-path list-coloring obstruction threshold

Two terminals are joined by $k$ internally disjoint paths of length two and $q$ paths of length three, with all path interiors disjoint. Every internal vertex receives a two-element list of natural-number colours. The allowed terminal-colour pairs form an arbitrary finite relation $R\subseteq\mathbb N^2$, which includes ordinary terminal lists as the product relation $A\times B$.

Let $d$ count diagonal pairs in $R$, $p$ count unordered pairs of distinct colours whose two orientations are both in $R$, and $s=|R|-2p-d$. The minimum number of length-three paths with which an internal list assignment can obstruct every allowed terminal pair is

$$
Q_R(k)=\left\lceil\frac d2\right\rceil+(p+s-k)_++(p-k)_+,
\qquad x_+=\max(x,0).
$$

Every assignment extends at least one allowed terminal pair when $q<Q_R(k)$. At equality there is an explicit assignment obstructing the entire relation, for arbitrary finite $R$ and arbitrary $k$.

## Proof

A length-two path blocks precisely the two orientations of its internal vertex's list. A length-three path can block a single off-diagonal pair, in which case it blocks no other pair, or at most two diagonal pairs. Counting both ordered pairs and their unordered colour sets gives two simultaneous lower bounds on the off-diagonal demand. The larger of these gives $(p+s-k)_++(p-k)_+$, while the diagonal demand costs at least $\lceil d/2\rceil$ additional paths.

For equality, put the reversible pairs first and use the length-two paths to cover up to $k$ unordered pairs. Each remaining ordered off-diagonal pair $(x,y)$ is blocked by successive internal lists $\{x,z\},\{y,z\}$ with $z=x+y+1$. Two diagonal colours $x,y$ can be blocked with two identical lists $\{x,y\}$, and a final unpaired colour uses the same single-pair construction. Extra length-two paths may receive arbitrary two-element lists.

## Formalisation and exact checks

- [MixedPathListColoring.lean](MixedPathListColoring.lean) defines obstruction predicates for the two path lengths using the colour choices at their internal vertices. The relation is represented by lists of reversible and singly oriented off-diagonal pairs together with diagonal colours. The distinctness hypotheses in `Theta.lower` are obtained by choosing one representative per unordered pair. `Theta.lower` proves the threshold's lower bound and `Theta.sharp` constructs an assignment attaining it. All eight named theorems use only `Init` in Lean 4.36.0.
- [verify.py](verify.py) independently enumerates the internal colour choices on each path and searches for covers of the allowed pairs. It checks all 65,536 relations on four terminal colours for $0\le k\le7$, using five colours for internal lists. There are 524,288 checks at the threshold and 509,952 checks immediately below it.

The axiom audit of all eight theorems uses only subsets of `[propext, Classical.choice, Quot.sound]`. The formalisation compiles with warnings as errors and passes ordinary and fresh kernel replay. Each exact verifier run produces `524288 509952` followed by a newline.

The directory pins `lean-toolchain` to `leanprover/lean4:v4.36.0`; `axioms_audit.txt` is the output of `lean -DwarningAsError=true CheckAxioms.lean` under that toolchain, and `SHA256SUMS` covers the committed files.

Run from this directory (elan selects 4.36.0 from `lean-toolchain`).

```sh
lean -DwarningAsError=true -o MixedPathListColoring.olean MixedPathListColoring.lean
LEAN_PATH="$PWD" leanchecker -v MixedPathListColoring
LEAN_PATH="$PWD" leanchecker --fresh MixedPathListColoring
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify.py
LEAN_PATH="$PWD" lean -DwarningAsError=true CheckAxioms.lean   # reproduces axioms_audit.txt
sha256sum -c SHA256SUMS
```

Publication priority remains unverified.
