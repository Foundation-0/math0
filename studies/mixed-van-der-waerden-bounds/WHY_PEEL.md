# Why remove one point from a repeated column?

A pattern with period 97 repeats the colour of position 1 at 98, 195 and 292.
Those four positions form an arithmetic progression.
Changing just one of them can keep the rest of the pattern intact.

Take the witness of length 427 for W(3,3,4,4,4).
Start with three colours that avoid four terms for every nonzero step modulo 97.
To make the pattern, give each nonzero residue 5^j the colour 2 + (j mod 3).
Give residue zero colour 2.

Every four-term progression still present has step divisible by 97.
The step is at most 142, so it must equal 97.
The interval consists of 97 columns of equal residues. Of these, 39 have five entries and 58 have four.

A column of five has two overlapping runs of four.
Move any one of the three shared entries to colour 0 or 1 and both runs break.
A column of four allows any of its entries to move.

Now the only risk is a triple in one of the two receiving colours.
The search chooses one point per column and assigns the 97 points to those colours while avoiding all such triples.
The [resulting word](witnesses/33444.txt) can be checked directly without any assumptions about the initial pattern.

## Two cases that need no repairs

For W(3,3,4,4) use the six digits `023123`.
The residue 5^j modulo 97 takes digit j mod 6, counting from the left at zero.
Residue zero takes colour 2. Start at residue 35 and read 201 consecutive residues, wrapping at 97.

For W(3,3,3,3,4) use `402413`, give zero colour 4 and start at residue 18.
Read 197 positions.
In each example the only residues that occur three times belong to colours that allow triples.
The independent scans check all other steps as well.
