# Two binary codes of weight eight and distance ten

These files give coding theorists 2,916 words of length 57 and 3,149 words of length 60. Each word has eight ones. Every pair differs in at least ten positions. The constructions improve two lower bounds in Brouwer's table.

| Length | Published lower bound | Code size | Gain | Published upper bound |
|---:|---:|---:|---:|---:|
| 57 | 2,905 | 2,916 | 11 | 5,187 |
| 60 | 3,146 | 3,149 | 3 | 6,697 |

The [findings](FINDINGS.md) compare the codes with the table on 27 December 2026. The [report](REPORT.md) explains how the search fills gaps between groups of words. Both maximum sizes remain open.

## Inspect the codes

Each line of [code57.txt](data/code57.txt) or [code60.txt](data/code60.txt) is a binary word. The rightmost digit is coordinate zero. Rows are sorted by their value as binary integers. The first pair at distance ten has row indices 0 and 1 for length 57, and 0 and 2 for length 60.

## Verify the results

Run these commands from the study directory. The default check needs a C++17 compiler, Python 3.10 or later and Lean 4.37.1 with its matching checker in `$HOME/.local/bin`. It works offline with the toolchain installed.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

The script rebuilds both codes from their orbit representatives, compares the files byte for byte and runs three independent exhaustive verifiers. It checks the data in the Lean source, builds a temporary copy with warnings treated as errors and replays the module in a fresh checker. The build and replay each take several minutes.

| Command | Scope |
|---|---|
| `bash verify.sh --computational` | All default checks through the Python tests, omitting the Lean build and replay |
| `bash verify.sh --discover` | Also regenerate both sets of orbit representatives from scratch, using about 2 GiB of memory |
| `python3 -I -B bounds.py --live` | Fetch the table, report any page digest change and check the nine recorded entries |

The Lean module imports only `Init`. The theorems `Records.A57_10_8` and `Records.A60_10_8` give the lower bounds. The two `certified` theorems also show that some pair attains distance ten. None of these four results depends on any axioms.
