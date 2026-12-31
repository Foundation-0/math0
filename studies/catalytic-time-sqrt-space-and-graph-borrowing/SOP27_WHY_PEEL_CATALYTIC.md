# Why a live word can serve as workspace

## T1. Why does ordinary traversal reserve so many words?

A parent needs its earlier children when its last child finishes. A depth-first evaluator that assigns each live value a distinct word therefore leaves up to d−1 siblings at each suspended level. In the no-sliding game even the parent placement needs a fresh slot. Erasing an earlier value frees space only by giving up immediate access to it. A future reader then needs a checkpoint or a recomputation.

The small witness has leaves 0,1,2 and gates (0,2)→3, (1,3)→4 and (0,4)→5. With three slots, placement of 4 forces eviction of 0. A seventh visit suffices to recover it. Four slots allow six visits. The obstruction comes from the rules specifying when a stored value counts as available.

## T2. Why can the catalytic traversal overwrite a sibling?

The sibling's owner is suspended. It needs the word on return and cannot inspect it in the meantime. Under this contract a subroutine may implement the permutation (X,y) ↦ (X,y+v) on a dirty pool X and a designated target y. Subtraction implements the inverse. Even a many-to-one gate can supply v because adding a fixed result to an unrelated target is injective in that target.

No inverse of the gate is required.

At each level the current target changes. A parent accumulator can itself become temporary storage in a child. On return the only changed block must be the child's own target. This stronger local obligation makes the next substitution legitimate. A root-only comparison would miss errors that happen to cancel later. A concurrent consumer would see temporary changes and is outside the contract.

## T3. Why does an arbitrary offset disappear?

Scaling an unknown X by a unit z is reversible. Translating by the true child values produces v+zX. A nonlinear gate applied once to these shifted inputs generally returns the wrong answer. After extension on a finite grid its value along this line is a polynomial of bounded degree D. Evaluation at zero is a fixed linear combination of D+1 separated samples.

That combination extracts exactly the desired value for every X. Inverse child calls and inverse scales then restore the individual registers.

Two facts do different jobs. The interpolation weights remove the unknown offset from the answer. The inverse operations restore the borrow itself. Over a bare power-of-two modulus the separated units are unavailable. Distributing shifted and unshifted factors instead uses x+v−x=v and (1−x−v)+x=1−v. This preserves the invariant with a more expensive schedule.

This traversal does not disprove pebbling lower bounds. A temporarily scrambled word is neither a readable pebble nor an erased one. The algorithm uses operations outside that game and pays for them through repeated calls, grid enumeration and exact control.

## T4. What cannot be borrowed away?

A deterministic continuation cannot separate two complete states that have become equal. If the caller requires two different restored tapes, their executions must remain distinguishable. Dropping one low bit during the four-element test preserves the answer while corrupting the loan. In the shear example the inverse multiplies a one-unit defect by −2 per level until modular wrap.

Reversibility on the live information is the requirement. A rounded intermediate that can be regenerated from intact input need not be a problem.

The same counting argument applies across an online prefix. If M tables can be distinguished by a later query and K bits must be returned to their owners, the prefix needs at least M·2^K states. Borrowing can reduce the extra memory needed while computing an answer on rereadable data. It cannot erase the information needed to distinguish future answers or restore the owners' strings.

The practical decision follows from these boundaries. Use direct traversal when the working set fits. Consider catalytic reuse only with exclusive access, replayable inputs, a specified exact representation and an explicit recomputation budget. No performance conclusion follows from bit counts alone.
