import Lake
open Lake DSL
package erz26
@[default_target] lean_lib Erz26BigDescent
@[default_target] lean_exe verify where
  root := `Main
