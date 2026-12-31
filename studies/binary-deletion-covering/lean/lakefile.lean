import Lake
open Lake DSL

package deletionCovering where
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib DeletionCovering

lean_exe axioms where
  root := `Axioms
