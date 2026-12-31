import Lake
open Lake DSL System
package «simple-or-double»
@[default_target]
target candidate pkg : FilePath := do
  let src := pkg.dir / "Solution" / "Candidate.lean"
  let out := pkg.dir / "Solution" / "Candidate.olean"
  let input ← inputFile src false
  buildFileAfterDep out input fun _ => do
    proc { cmd := "lean", args := #["-j2", "--tstack=400000", "-o", "Solution/Candidate.olean", "Solution/Candidate.lean"] }
