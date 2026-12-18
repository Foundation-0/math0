# Exhaustive survey of small starts

[orbit_survey.c](orbit_survey.c) (C, GMP) runs the forced step of [TAIL.md](../TAIL.md), Lemma 2, from every reduced $c/d$ with $1\le c<d\le D_{\max}$, stopping at numerator 1, after 60 steps, or when the denominator exceeds $2^{22}$ bits. It records the longest transient, the longest maximal unit-rise run and every Lemma 3 violation (a run of length at least some prime factor of $a_N$; none occur). [orbit_survey.py](orbit_survey.py) is an independent Python implementation, practical only for small $D_{\max}$ because it factors multipliers by trial division; it is part of [../replay.sh](../replay.sh) at $D_{\max}=300$. [single_orbit.c](single_orbit.c) follows one orbit without the bit cap and prints, at each step, the numerator, the error, the cancellation, the size of $a_n$ and its least prime factor up to $10^5$ (0 if none).

```sh
./run.sh
```

rebuilds both programs in a temporary directory and regenerates [survey_c_300.txt](survey_c_300.txt), [survey_c_1000.txt](survey_c_1000.txt), [survey_c_3000.txt](survey_c_3000.txt), [orbit_3_2879.txt](orbit_3_2879.txt) and [survey_py_300.txt](survey_py_300.txt) in about ten seconds (gcc and GMP required). The single orbit $3/2879$ exceeds the bit cap at step 19 and terminates at step 20.
