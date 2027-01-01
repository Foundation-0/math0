# Source snapshot receipt

Status is `uncompiled_source`. Upstream revision is `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. All
five exact headers are active with proof bodies and no added hypotheses. Quadratic and Circle supply
AffineLift.tensorToScales through finiteLift and halving. Both source checkers passed all finite
certificates and negative mutations.

Normal, -O, -OO and isolated runs used -B, with and without references. All 32 ordinary and strict
invocations returned zero, with 0 B stderr and PYCACHE=0. Output was byte-identical per checker.
Static output was 433 B with SHA256
de1ce061cffb6ae4db0485b1b703b2558fb35f9acbea98011db657504a40fe55.

Independent output was 692 B with SHA256
16d4b966bd442a8517f237634de21773e0fbd3cf7c9748bdbf61466372d96f4c. SHA256SUMS.txt covers the five
sources, two scripts, two reports, sieve, receipt and README. Separate serialized compilation and
fresh kernel checks remain pending.