/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import Erdos1082.Defs

public section

/-! Kernel evaluation of the ceiling tables and the witness at `(107, 36)`. -/

namespace Erdos1082.Internal.Ceiling
open Erdos1082.Ceiling

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
theorem pass110 : check 12 110 110 1 0 1 0 110 0 [19,18,17,15,13,11,8,6,3] = true := by decide +kernel
theorem pass113 : check 12 113 1000 1 0 0 0 1000 0 [185,173,161,146,128,108,86,63] = true := by decide +kernel
theorem pass217 : check 12 217 1000 2 0 0 0 1000 0 [190,184,178,171,165,159,151,142,132,121,110,99,87,75,63,51] = true := by decide +kernel
theorem pass500 : check 12 500 10000 0 1 0 0 10000 0 [1875,1848,1822,1795,1768,1741,1714,1687,1660,1633,1604,1573,1539,1504,1466,1427,1386,1343,1299,1254,1208,1161,1113,1065,1015,965,914,863,812,760,707,655,602,549,495,442,388,334,280,226,172,118] = true := by decide +kernel

theorem affine107 : check 11 107 107 1 0 1 0 107 0 [19,18,16,14,12,10,7,5,2,0] = true := by decide +kernel
theorem affine211 : check 11 211 211 2 0 1 0 211 0 [40,39,38,36,35,33,31,29,27,25,23,20,17,15,12] = true := by decide +kernel
theorem affine214 : check 11 214 214 2 0 1 0 214 0 [41,40,39,37,36,35,33,31,29,26,24,21,19,16] = true := by decide +kernel
theorem affine800 : check 11 800 10000 0 1 0 0 10000 0 [1915,1899,1883,1867,1851,1834,1818,1802,1786,1770,1753,1737,1721,1704,1687,1669,1650,1630,1609,1587,1565,1542,1518,1493,1468,1442,1415,1388,1361,1333,1304,1276,1246,1217,1187,1157,1126,1095,1064,1033,1001,969,937,905,873,840,808,775,742,709,676,643,609,576,543,509,476,442,408,374,341,307,273,239,205,171,137,103] = true := by decide +kernel

theorem dual : witness 0 112 [20,19,17,15,13,11,8,5,3,1,0] = true := by decide +kernel

end Erdos1082.Internal.Ceiling
