export OMP_NUM_THREADS := 1
PYTHON ?= python3

.NOTPARALLEL:
.PHONY: check exact native regenerate bench clean

check: exact native

exact:
	sha256sum --check SHA256SUMS
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py
	$(PYTHON) -I -B -W error test_mutants.py

native:
	$(MAKE) -C native check

regenerate:
	$(PYTHON) -I -B -W error verify.py --write

bench:
	$(MAKE) -C native bench

clean:
	$(MAKE) -C native clean
