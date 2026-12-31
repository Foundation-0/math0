# Coefficient sources and licences

Kirill Khoruzhii, Patrick Gelß and Sebastian Pokutta supply the [original rational formula](https://github.com/khoruzhii/flip-cpd/blob/9eeb17f487f14103d7128cf290ae61535d8983b1/data/schemes_paper/ss-333-rank14-rec-0-2-0-q.txt). [published.txt](published.txt) preserves it under the [MIT licence](LICENSE.reference).

In [reference.txt](reference.txt), fractions are reduced modulo three and output coefficients are grouped by product. The new circuit derives from that reduction.

Dustin Reed's [exact rank preprint and supplement, version 2.0.1](https://doi.org/10.5281/zenodo.25469924) include the certificate for the field of three elements. [reed.json](reed.json) is an unchanged copy of that certificate under [Creative Commons Attribution 4.0](https://creativecommons.org/licenses/by/4.0/).

[comparison.txt](comparison.txt) groups its factors by product and replaces 2 with −1. Both files serve as comparisons.

The manifest records the original files alongside the conversions. The first Python oracle parses both originals and checks the converted values.
