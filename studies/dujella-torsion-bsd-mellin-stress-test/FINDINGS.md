# Findings and falsifiers

- VERIFIED. ICARM 5641 has k = 10214076922742683600412098584941792089884 and 18 exact points. A nonzero cleared residual falsifies membership. See icarm_curve_5641.html:58 and independent_crosscheck.py:132.

- VERIFIED. k = 2²·3³·401·1201·196375809688292829164869970064773 and Δ = −432k². A failed prime certificate or invariant identity rejects it. See verify_dujella_bsd.py:38 and VERIFICATION_RECEIPT.json:609.

- VERIFIED. The bad types are I0*, III*, II, II, II. The Tamagawa product is 4. A different residue cubic or translated valuation changes this conclusion. See verify_dujella_bsd.py:91.

- VERIFIED. Binary rank 18 and odd saturation index. A repeated column or fewer than 262144 subset sums fails. See VERIFICATION_RECEIPT.json:3327 and independent_crosscheck.py:155.

- VERIFIED. Rank ≥36 over Q(√−3), torsion trivial. Test the twist equation, tripling, and split orders 13 and 43. See independent_crosscheck.py:336 and VERIFICATION_RECEIPT.json:413.

- VERIFIED. R_W rounds to 4560850669596653123947.2839472155444997380181107198846937101502138684250155. Falsify by a failed lower pivot or rounding-cell escape. See verify_dujella_bsd.py:271 and DUJELLA_BSD_STRESS_TEST.md:214.

- VERIFIED. floor(10^80 Ω) = 90307916138744566006170190457866759084353276023656470792938694993133600816. The beta series and AGM must agree. See verify_dujella_bsd.py:300.

- VERIFIED arithmetic. The 389A1 lower corner is 593303/4000000 and 60781250000/10801364343 < 9. Dropping oddness admits 4. See verify_dujella_bsd.py:536.

- OBSTRUCTION. #Sha = L* I² T²/(C Ω R_W) under the stated inputs. Ignoring I = 3 loses a factor 9. See SquareGate.lean:6 and VERIFICATION_RECEIPT.json:3747.

- OBSTRUCTION. floor(9·4ΩR_W) = 148277131124857758. The n=1 absolute Mellin term exceeds 277872442529900378309313691648/79930202625. Signed cancellation escapes this obstruction. See DUJELLA_BSD_STRESS_TEST.md:289.

- PARTIAL. Exact rank, full index, L^(18)(1)/18! and #Sha for 5641 are undetermined. A mod-2 minor cannot remove the odd index. See DUJELLA_BSD_STRESS_TEST.md:274.

- VERIFIED table audit. All 26 types occur. d20 = 23527693330602837355 and d38 = −13080202451791728142732419552620039421. Test against torsquad.html:111.

- PARTIAL. The harvest does not define d250, d173 or d235. A subscript is insufficient to identify the field. See torsquad.html:74 and DUJELLA_BSD_STRESS_TEST.md:339.

- VERIFIED. Benamara pairs give 6+4, 6+4, 5+5 and torsion order 9. A singular binary minor or failed twist relation falsifies the certificate. See verify_dujella_bsd.py:828.

- VERIFIED. Costa and Lozano-Robledo give 32+2 with signs (+1,−1). Test the prime chains and all local factors. See independent_crosscheck.py:525 and VERIFICATION_RECEIPT.json:3986.

- VERIFIED. Rational ranks 22 and 10 from dimensions (6,18) and (11,1). Incomplete local images or lost Kummer columns invalidate the matching upper and lower bounds. See verify_dujella_bsd.py:730.

- PARTIAL. Twist dimensions (5,10) and (3,2) give odd 2-Selmer parity. A divisible Sha defect can change rank parity. All four gains 10→11, 8→9, 22→23, 10→11 remain conditional here. See DUJELLA_BSD_STRESS_TEST.md:529.

- VERIFIED. Six identical receipts, zero warnings, 13/13 controls rejected per run. Any byte difference fails replay. See VERIFICATION_RECEIPT.json:3312 and README.md:29.
