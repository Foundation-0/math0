.DEFAULT_GOAL := check
.DELETE_ON_ERROR:
export OMP_NUM_THREADS := 1
PYTHON ?= python3
include native/build.mk

.PHONY: check certificates regenerate clean force

check: certificates native-check

certificates: build/prefix.txt
	$(PYTHON) -I -B certificates.py check
	$(PYTHON) -I -O -B certificates.py check
	$(PYTHON) -I -B -W error certificates.py check
	sha256sum --check --strict SHA256SUMS
	$(PYTHON) -I -B -W error binary32.py

regenerate: build/prefix.txt
	$(PYTHON) -I -B -W error certificates.py regenerate

build/oracle.dat: vectors.py force
	@mkdir -p build
	$(PYTHON) -I -B -W error vectors.py

build/summatory: summatory.c Makefile native/build.mk
	@mkdir -p build
	$(CC) $(native_strict) $(native_sanitise) -O3 $< -o $@

build/prefix.txt: build/summatory force
	$< > $@

clean:
	rm -rf build
