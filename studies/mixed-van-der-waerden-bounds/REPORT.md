# Search and verification

Each result rests on a finite colouring of an interval.
The search uses periodic patterns to reduce how many entries it needs to choose.
All three numerical checks and the proof examine the resulting words directly.

## Search

For each prime p, the program visits the nonzero residues in order of successive powers of a generator.
It repeats a short list of colours along that order and assigns zero separately.
It checks every starting residue and every nonzero step modulo p.

Two cases use the longest valid rotation of a fixed period.
In six others, the search starts with 3p + m positions and adjusts the repeated columns.
For (3,3,3,4,4) it also splits a whole colour class into three parts.
The other two classes retain their four-term restriction.

The search program turns each possible forbidden progression into a list of choices that would complete it.
A change touches only lists containing the old or new choice.
For a list with one missing choice, the program charges that choice one unit of cost.
It also counts the violations that changing each column would remove.

Each iteration picks an active violation and tries a change to one of its entries.
The search discourages recent changes, sometimes makes a random move and gradually reduces the chance of accepting a higher cost.
When the best count drops to two or less, the iteration limit can triple.

The two threads have separate seeds. The first thread wins ties regardless of scheduling.
Starting patterns include quadratic residues, mirrored choices and small changes to the last valid word.
For a centred symmetric pattern with an even number of columns of four and no longer columns, the program can start with a palindrome.

## Replay

Each line of `replay.txt` supplies one argument list for the compiled program.
The two fixed rotations need only the length tuple.
The other lines give the tuple, offset, first and last m, starts per thread per offset, and base iteration limit.
Offset -1 distributes a scan of rotations over both threads.

```sh
g++ -O3 -std=c++17 -fopenmp search.cpp -o /tmp/progression-search
/tmp/progression-search 33444 0 97 136 4 3100
```

The last command prints the 427 digits and a line feed to standard output.
Progress and the count of tests go to standard error.
Fixed iteration budgets make the successful runs repeatable.
The audit sets a 45-second limit on each replay.

Adding `-DPROFILE` prints attempted and accepted moves.
On two threads the run with arguments `445 30 22 22 5 200000` accepted 4,518,754 moves in 0.57 seconds.
For `3444 29 40 40 8 50000` it accepted 1,695,698 in 1.14 seconds.
Both trials ended without a witness. A failed search supplies no upper bound.

## Independent checks

The first Python program starts at each position and tries every positive step that fits.
For length k, step d permits N minus (k minus 1) times d starts.
Counting separately for each colour gives 1,635,969 tests across the eight words.

The second program groups positions by colour and tries pairs as the first two terms.
After the endpoint check, 78,901 pairs remain.
Every omitted case already fails at the first or second term.
The program computes the full count separately by summing the arithmetic series.

The audit compares each program’s output across three interpreter modes.
It forces a progression of each forbidden colour in turn, then tests truncation and an invalid digit.
The [audit output](checks/replay.txt) includes the counts for each word.

## Formal proof

Lean uses positions 0 through N minus 1. Shifting every index by one preserves the step.
The colour at index i is digit i of a natural number in base eight, with the first position in the units place.
The audit compares the packed number with the reversed digit string and checks the theorem parameters.

For a start a, only its own colour can give a violation.
The checker computes a step limit m and verifies that step m + 1 ends outside the interval.
This last inequality proves that every legal step was included.
For each step it finds a term with a different colour.

The theorem `checkSound` proves the alphabet and progression conditions.
The theorem `lower` restricts a valid colouring to every shorter interval.
Thus every interval length that forces a progression is at least N + 1.
This is the meaning of `WGe` in [Bounds.lean](lean/Bounds.lean).

The [clean build and fresh replay](checks/lean.txt) used Lean 4.37.1 with only Init.
The build took 6.85 seconds and fresh replay took 53.09 seconds.
The largest recorded resident set was 635,804 KiB.
All eight bound theorems report zero axiom dependencies.
