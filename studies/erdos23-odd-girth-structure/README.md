# Odd girth, bipartization and extremal structure

[Degree concentration and equality at odd girth eleven](K5.md) extends
[#311](https://github.com/Foundation-0/math0/pull/311) by extracting ten
degree witnesses and using one perturbation for all cuts. A nonempty graph
of odd girth at least 11 with $D_2=N^2/121$ must be a balanced complete
blow-up of $C_{11}$. The written proof uses independently checked integer
arithmetic. No human review or end-to-end formal verification is asserted.

Run from this directory with Python 3 and the standard library.

```sh
python3 -I -B -W error check_equality.py data/ERDOS23_K5_CERT.json
```

Expect 1,359 orbits, 190 tight, 10 degree estimates and `PASS`. The bundled
certificate belongs to the authors of #311. OpenAI Codex developed the
extension and verifier. This study makes no claim to priority or to a
solution of [Erdős Problem 23](https://www.erdosproblems.com/23) or of the
unrestricted general conjecture.
