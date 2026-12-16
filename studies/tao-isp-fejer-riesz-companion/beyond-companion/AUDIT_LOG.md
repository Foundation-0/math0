# Evidence and error log

The plan was hashed before the searches. The hash is local evidence only. There is no external timestamp or independent novelty ruling.

| Test | Disposition | Consequence |
|---|---|---|
| Impose the original radius on every multiplier | Survives as a separate optimization | The 38-slot optimum still holds |
| Use 2 as the leading lower bound for the norm problem | Falsified | Variable links give the trace constant, overlapping cycles also work with fixed links |
| Treat the old column test as necessary | Falsified | It fails at every balanced packet count in the grid |
| Substitute the two power tests at exponent d for the simultaneous endpoint condition | Falsified | The 8-slot core passes the two separate tests and fails the strong pair |
| Reduce the half-link two-band example from 13 to 12 | Falsified for that family | A negative rational pivot survives. A reflected band repairs the strong pair at 11 |
| Use one approximate square-zero block at D=2 | Falsified | The rank bound forces norm at least one |
| Read mere integrality of atom counts as integer coefficients | Rejected | The constant term of the reversed nonzero-root polynomial rules it out |
| Use a first harmonic rounding trial without the sine of order six | Rejected | The interpolation conditions on values and tangential derivatives were not guaranteed. All 12 conditions are now checked |
| Initial tile recursion | Corrected before release | Missing lower-part zeros in an empty remainder produced a disagreement. The independent length recurrence and the tile expansion now agree throughout the grid |
| Read Definition 14.3 as a chain gap of three | Corrected after release | Tao's example after the definition gives \(i<j-1\), a gap of two. Under exact anchors the gap is \(-1\bmod d\), so every minimum and every recorded boolean is unchanged. The certificate hash is unchanged |
| Numerical exploration | Search only | A larger trial linear program met the imposed virtual-memory ceiling. Smaller searches yielded rational cuts. Only the direct integer Bernstein cover and lattice exclusion certify them |

The verifier rederives all final rational data without reading earlier certificates. It checks the preregistration digest, and its three executions generate the same certificate. The all-parameter proofs and the phase algorithm are mathematical arguments in the report. No formal proof assistant or global prior-art ruling is claimed.

The reproduction commands are relative to this directory.
