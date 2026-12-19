import Erz26BigDescent

def main : IO Unit :=
  for n in [1:13] do
    IO.println ((List.range n).map (Erz26.B n))
