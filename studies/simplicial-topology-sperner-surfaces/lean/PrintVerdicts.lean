import SimplicialTopology

/-! Prints the verdicts of all stored certificates and all random corruptions, in order. -/

open SimplicialTopology

#eval IO.println (toString (storedRows.map (fun r => verdict r.1)
  ++ mutantRows.map (fun r => verdict (applyAll r.1 r.2.1))))
