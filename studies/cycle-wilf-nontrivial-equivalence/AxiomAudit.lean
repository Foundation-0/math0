import Lean
import CycleWilf

/-!
# Audit of every declaration in the package

This file imports `Lean` for its inspection tools. The proof modules do not. The command fails if a
proof module imports anything outside `Init` and this package, or if any declaration, including the
ones Lean generates, uses an axiom other than `propext` and `Quot.sound`. The compiler adds a copy
named `_unsafe_rec` for some recursive functions. No proof can refer to these, so they are counted
separately.
-/

open Lean Elab Command

elab "#audit_package" : command => do
  let env ← getEnv
  let mut mods := 0
  let mut total := 0
  let mut theorems := 0
  let mut named := 0
  let mut compiled := 0
  let mut seen : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`CycleWilf).isPrefixOf name do continue
    mods := mods + 1
    for i in data.imports do
      unless i.module == `Init || (`CycleWilf).isPrefixOf i.module do
        throwError "module {name} imports {i.module}"
    for c in data.constants do
      total := total + 1
      if c.isTheorem then
        theorems := theorems + 1
        unless c.name.isInternalDetail do named := named + 1
      if c matches .axiomInfo _ then throwError "axiom declared: {c.name}"
      if c.name matches .str _ "_unsafe_rec" then compiled := compiled + 1
      else if c.isUnsafe || c.isPartial then throwError "unsafe or partial: {c.name}"
      for a in ← liftCoreM (collectAxioms c.name) do
        unless a == ``propext || a == ``Quot.sound do throwError "{c.name} uses {a}"
        seen := seen.insert a
  logInfo m!"modules {mods}, declarations {total}, theorems {theorems}, named {named}, \
    compiler copies {compiled}, axioms {seen.toList}"

#audit_package

#print axioms CycleWilf.nontrivial_equivalence
#print axioms CycleWilf.nontrivial_equivalence_sets
#print axioms CycleWilf.nontrivial_every_size
#print axioms CycleWilf.cav_plus_rc
