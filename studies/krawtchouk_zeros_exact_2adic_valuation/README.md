# Exact 2-adic valuations of binary Krawtchouk coefficients

This bundle proves an exact 2-adic valuation formula for binary Krawtchouk coefficients on an explicit parameter family, which settles non-vanishing there. The result is a sufficient condition, not a complete characterization of the zero locus: two boundary loci remain open and are marked as such. Krawtchouk polynomials date to 1929 and are standard in coding theory; the valuation tool is Kummer's theorem (1852).

Let $K(A,B,k)$ be the coefficient of $x^k$ in $(1-x)^A(1+x)^B$, and put $n=A+B$. For a nonzero integer $m$, $v_2(m)$ is the exponent of two in $|m|$. Write $r=v_2(n)$ and $\delta=1+v_2(A)+v_2(k)-r$.

A triple is admissible when $r\ge1$, $1\le A\le k\le n$ and $A<2^r$. The boundary means $\delta=0$. The theorem states that for every admissible triple outside the open cases, namely an odd index with $\delta=0$ and both indices even with $\delta<0$,

$$
v_2(K(A,B,k))=v_2\binom{n}{k}+\min(0,\delta),
$$

so $K(A,B,k)\ne0$ on that region. This includes both-even triples with $\delta\ge0$, where the valuation equals $v_2\binom{n}{k}$ exactly.

For power-of-two totals and $k<n$, the boundary consists of the admissible triples where $A=n/2$ or $k=n/2$. Every coefficient on that boundary vanishes. Other even totals admit both zero and nonzero boundary examples. The [manuscript](MANUSCRIPT.md) gives the proof, the boundary analysis and exact zero witnesses.

## Replay

Run from the bundle directory with version 3.10 or later of the language runtime. The verifiers use only the standard library.

```sh
python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

The check rebuilds the certificate, checks all eight manifest entries and runs the mutation and guard controls. Temporary files go outside the bundle. Run `python3 -I -B verify_bundle.py --write` to regenerate the certificate, receipt and manifest after source edits.

| File | Purpose |
| --- | --- |
| [verify_krawtchouk_2adic.py](verify_krawtchouk_2adic.py) | Signed binomial convolution and term-by-term rational checks |
| [independent_oracle.py](independent_oracle.py) | Integer recurrence and binary digit counts |
| [mutate_krawtchouk_2adic.py](mutate_krawtchouk_2adic.py) | Live arithmetic mutations, certificate tampering and crash controls |
| [verify_bundle.py](verify_bundle.py) | Coverage, path, manifest and source exactness checks |
| [CERTIFICATES.json](CERTIFICATES.json) | Exact coefficients, valuations and finite coverage counts |
| [BUNDLE_RECEIPT.json](BUNDLE_RECEIPT.json) | Per-control outcomes and the replay output digest |
| [SHA256SUMS.txt](SHA256SUMS.txt) | Digests of the other eight files |

Both engines checked 93,665 coefficients through $n=64$. The theorem region covers 4,236 admissible triples, namely 3,040 with an odd index and $\delta<0$, 528 with an odd index and $\delta>0$, and 668 both-even triples with $\delta\ge0$, plus 8 further qualifying triples up to $n=512$, with 0 counterexamples.

The grid holds 1,184 zeros, all inside the open or excluded regions. The control suite measures 24 source mutations, 28 certificate rejections across the two engines, 28 crash controls and 72 guard rejections.
