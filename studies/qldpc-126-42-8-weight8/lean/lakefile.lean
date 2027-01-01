import Lake
open Lake DSL

package hunt where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib Hunt
