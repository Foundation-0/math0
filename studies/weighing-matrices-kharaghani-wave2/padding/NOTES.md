# Weights from aperiodic sequences

The method uses [Koukouvinos and Seberry, Corollary 10 and the following observation](https://documents.uow.edu.au/~jennie/WEBPDF/1997_05.pdf#page=6). If the sum of the aperiodic autocorrelations of four words vanishes away from zero, padding to any common length m preserves that property. At a cyclic shift h strictly between 0 and m, the aggregate periodic correlation is the sum of the aperiodic values at h and m−h. Applying the Goethals-Seidel array gives order 4m and weight equal to the total original support.

There are two input families.

* [Binary base sequences](upper/NOTES.md) with lengths r+1, r+1, r, r give weight 4r+2 whenever m ≥ r+1. The archived inputs cover r from 24 to 43.
* [T-sequences](lower/NOTES.md) of length t form a four-row array X with one signed unit in each column. Multiply X on the left by a weighing matrix Q of order four and weight j = 3 or 4. Every column of QX is a signed column of Q. Inner products between columns are multiplied by j since the column Gram of Q is jI. Summing at each lag gives aggregate aperiodic correlation jt at zero and zero elsewhere. Hence weight jt is available whenever m ≥ t. The archived lengths are 24 through 47 and 53, 55, 57.

For example, taking t = 42, j = 4 gives weight 168 at orders 172, 180 and 188 with exactly the same four nonzero prefixes. The T-sequence of length 42 itself follows by doubling one of length 21 built from a base sequence of lengths 11, 11, 10, 10. This derivation also explains why two entries marked open in the order-180 classification have a second construction.

[check.py](check.py) checks the 47 input quadruples, all 59 deductions and their weights directly. For the 50 results at orders 164, 172 and 188 it also compares the four constructed words against the archived generators. The nine other parameters with the derived label have independent generators in the archive, four on the group of order 45 and five using eight circulants. Every archived generator is separately expanded and checked by full integer row products. The [comparison](../frontier/comparison.csv) records 57 padding removals. The two other derived weights, 148 and 164 at order 180, were already outside the final six listed in the public inventory.
