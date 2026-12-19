override export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT_PY := $(PYTHON) -I -B -W error

.NOTPARALLEL:
.PHONY: check proof-check generate clean build/fixtures.txt

check: proof-check native-check bench

build:
	mkdir -p $@

proof-check:
	sha256sum --check SHA256SUMS
	$(PYTHON) -I -B certify.py check
	$(PYTHON) -I -O -B certify.py check
	$(STRICT_PY) certify.py check

generate:
	$(STRICT_PY) certify.py generate

build/fixtures.txt: | build
	$(STRICT_PY) certify.py fixtures > $@.tmp
	mv $@.tmp $@

include native/native.mk

clean:
	rm -rf build
