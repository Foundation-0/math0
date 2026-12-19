/-
SeriesParallelResistance — live kernel dependency audit.

Prints `#print axioms` for EVERY exported theorem of `SeriesParallelResistance.lean`.
Each must depend only on the standard `Init` axioms (`propext`, `Quot.sound`,
`Classical.choice`) or on none. No proof-hole, reduce-bool, or compiler-trust
axioms are permitted.

Build & run (pure toolchain, zero external packages):
  lean -o <dir>/SeriesParallelResistance.olean SeriesParallelResistance.lean
  LEAN_PATH=<dir> lean VerifyAxioms.lean
-/

import SeriesParallelResistance

-- Section 1: PosRat exact order (6)
#print axioms SeriesParallelResistance.PosRat.le_refl
#print axioms SeriesParallelResistance.PosRat.lt_imp_le
#print axioms SeriesParallelResistance.PosRat.eq_imp_le
#print axioms SeriesParallelResistance.PosRat.eq_symm
#print axioms SeriesParallelResistance.PosRat.le_trans
#print axioms SeriesParallelResistance.PosRat.eq_of_num_den_eq

-- Section 2: series & parallel commutativity / associativity (4)
#print axioms SeriesParallelResistance.series_comm
#print axioms SeriesParallelResistance.parallel_comm
#print axioms SeriesParallelResistance.series_assoc
#print axioms SeriesParallelResistance.parallel_assoc

-- Section 3: strict parallel gain / dominance, strict series gain (6)
#print axioms SeriesParallelResistance.parallel_lt_left
#print axioms SeriesParallelResistance.parallel_lt_right
#print axioms SeriesParallelResistance.parallel_le_left
#print axioms SeriesParallelResistance.parallel_le_right
#print axioms SeriesParallelResistance.series_gt_left
#print axioms SeriesParallelResistance.series_gt_right

-- Section 4: Thomson-Rayleigh monotonicity, non-strict + strict (6)
#print axioms SeriesParallelResistance.series_mono
#print axioms SeriesParallelResistance.parallel_mono
#print axioms SeriesParallelResistance.series_strict_mono_left
#print axioms SeriesParallelResistance.series_strict_mono_right
#print axioms SeriesParallelResistance.parallel_strict_mono_left
#print axioms SeriesParallelResistance.parallel_strict_mono_right

-- Section 5: tree monotonicity (1)
#print axioms SeriesParallelResistance.effRes_mono

-- Section 6: strict back-pressure / Lyapunov propagation (5)
#print axioms SeriesParallelResistance.effRes_strict_raise
#print axioms SeriesParallelResistance.backpressure_strict_and
#print axioms SeriesParallelResistance.backpressure_strict_and_right
#print axioms SeriesParallelResistance.backpressure_lyapunov_or
#print axioms SeriesParallelResistance.backpressure_lyapunov_or_right

-- Section 7: channel addition + Physarum erosion descent (3)
#print axioms SeriesParallelResistance.add_or_branch_strict_drop
#print axioms SeriesParallelResistance.physarum_erosion_strict_drop
#print axioms SeriesParallelResistance.leaf_erosion_drop
