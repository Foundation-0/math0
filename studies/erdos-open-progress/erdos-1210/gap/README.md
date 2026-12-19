## An exact integrality gap at n = 1328

[gap.txt](gap.txt) gives three pairs of matching primal and dual certificates. Run `timeout -k 5 30 python3 -IB simplex.py` in this directory to regenerate the data. The generator initializes the simplex basis with the highest available prime powers. Columns costing no more than the sum of those singleton weights can be dropped, since any use of them can be replaced by the corresponding singletons. Rational pivots maintain the basis, and the final singleton reduced costs recover the dual prices. The generator checks coverage of every surviving integer, including dropped columns.

Each group starts with a label and total value. Its X line lists positive primal coefficients with integer keys a, and its Y line lists prices with prime keys p. Omitted entries are zero. All primal assignments include a = 1 with coefficient one. Each prime can occur with total coefficient at most one. For every remaining integer a from 2 to 1327, prices of its distinct prime factors must sum to at least 1/(1328 − a). Add the fixed contribution of 1 and any forced choice to the sum of prime prices.

* FREE gives the unrestricted fractional optimum. It places half weight on 101, 113, 331, 1243, 1309, 1313, 1323, 1324 and 1326. The three supports of 1309, 1323 and 1326 intersect pairwise at 7, 3 and 17, with no prime common to all three.
* OUT excludes 1326 only.
* IN forces 1326, credits 1/2 to the fixed contribution, and leaves only integers coprime to 1326 for the residual cover.

Both branch assignments are integral. OUT exceeds IN by 41636680925527/4153492535219780. Therefore the full integral optimum is OUT. FREE exceeds OUT by **25376786565731/9318778155326520**. This finite difference alone says nothing about unbounded growth with n.
