export OMP_NUM_THREADS := 1
PYTHON ?= python3

.PHONY: check python generate clean
# Keep timing separate from parallel compilation and verification.
.NOTPARALLEL: check
check: python sanitize bench

python:
	mkdir -p build
	$(PYTHON) -I -B verify.py --header > build/normal.txt
	$(PYTHON) -I -O -B verify.py > build/optimised.txt
	$(PYTHON) -I -B -W error verify.py > build/warnings.txt
	cmp build/normal.txt build/optimised.txt
	cmp build/normal.txt build/warnings.txt
	cat build/normal.txt
	sha256sum --check SHA256SUMS

build/named.h: python
	@test -f $@

generate:
	$(PYTHON) -I -B -W error verify.py --generate

clean:
	rm -rf build

include native/rules.mk
