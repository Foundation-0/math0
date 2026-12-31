# How many bits decide a quadratic step?

Two tables of character values can each have integral Fourier coefficients and lose integrality when joined. For readers working with multiquadratic point lattices, the proof gives the shortest universal test based on assigning each table a colour and comparing the colours.

At rank three the tables have eight entries each. The residue test in *Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture* can distinguish 32,768 integral tables after sign normalisation. Four bits suffice to decide every join. All 16 colours occur, with 2,048 residue tables in each.

## The test

Index each table by subsets of $n$ coordinates. Choose signs so that each entry is $1$ modulo $4$. For each subset $S$ of size $d\ge2$, multiply the entries indexed by all subsets of $S$. On an integral table this product is $1$ or $1+2^d$ modulo $2^{d+1}$. Record which value occurs.

Two integral tables join exactly when every recorded bit agrees. All $2^n-n-1$ bits vary independently. The [findings](FINDINGS.md) give examples and counts. The [proof](REPORT.md) covers odd entries, higher precision and the precise role of this test in the subtower argument.

## Verification

Run the [replay script](replay.sh) from the unpacked directory. It verifies the file inventory, builds in a temporary directory, checks the dependencies of all 132 named theorems and replays the proof. An independent integer and rational calculation compares three runs against the saved results.

The prior character test is N0. Its all-rank product form is an N1 consequence. The relative theorem and sharp colouring are N2 candidates for novelty. Priority is unconfirmed. The minimum applies to all normalised integral tables, and a particular arithmetic tower may use fewer colours.
