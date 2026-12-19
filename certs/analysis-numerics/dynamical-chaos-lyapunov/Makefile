export OMP_NUM_THREADS := 1
export WEIGHTS := 0
.NOTPARALLEL:
.DELETE_ON_ERROR:
PYTHON ?= python3
CC ?= cc
STRICT := -std=c11 -O3 -Wall -Wextra -Werror
FP := -ffp-contract=off -fexcess-precision=standard
SAN := -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all
VERIFY := csrc/verify.c csrc/interval.c csrc/torus.c csrc/obstructions.c
KERNEL := csrc/kernels.c csrc/kernels.h
DATA := data/certificates.txt

.PHONY: all check test verify sanitize bench clean regenerate hashes manifest audit
all: build/verify build/libkernels.so build/kernel_test build/bench

build:
	mkdir -p $@

build/verify: $(VERIFY) csrc/cert.h Makefile | build
	$(CC) $(STRICT) $(FP) $(VERIFY) -o $@

build/verify_san: $(VERIFY) csrc/cert.h Makefile | build
	$(CC) $(STRICT) $(FP) $(SAN) $(VERIFY) -o $@

build/libkernels.so: $(KERNEL) Makefile | build
	$(CC) $(STRICT) -fPIC -shared csrc/kernels.c -o $@

build/kernel_san: csrc/kernel_test.c $(KERNEL) Makefile | build
	$(CC) $(STRICT) $(SAN) csrc/kernels.c $< -o $@

build/kernel_test build/bench: build/%: csrc/%.c $(KERNEL) Makefile | build
	$(CC) $(STRICT) csrc/kernels.c $< -o $@

verify: build/verify
	$(PYTHON) -I -B src/certify.py
	build/verify $(DATA)

test: all
	build/kernel_test
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags src/certify.py; \
		$(PYTHON) $$flags -m unittest discover -s tests; \
	done

sanitize: build/verify_san build/kernel_san
	build/verify_san $(DATA)
	build/kernel_san
	SANITIZED_VERIFIER=1 $(PYTHON) -I -B -W error tests/test_corruptions.py

check: hashes verify test sanitize

bench: build/bench
	build/bench

regenerate: build/verify
	$(PYTHON) -I -B src/certify.py --generate > build/certificates.txt
	build/verify build/certificates.txt
	mv build/certificates.txt $(DATA)

hashes:
	sha256sum -c SHA256SUMS

manifest: | build
	git ls-files -z -- ':!SHA256SUMS' > build/files
	xargs -0 sha256sum < build/files > build/manifest
	mv build/manifest SHA256SUMS

audit:
	$(HOME)/.local/bin/aletheia audit-check . --json

clean:
	rm -rf build
