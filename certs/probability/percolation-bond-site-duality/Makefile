.DEFAULT_GOAL := check
.NOTPARALLEL:
.DELETE_ON_ERROR:
override export OMP_NUM_THREADS := 1
export LC_ALL := C
PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all
SRC := native/simd.c native/simd_kernels.h
FILES = .gitignore LICENSE Makefile README.md PROOFS.md $(sort $(wildcard *.py native/*.c native/*.h data/*.jsonl))

.PHONY: check python native sanitize bench regen manifest integrity clean

check: integrity python sanitize
	@echo "PASS"

integrity:
	sha256sum --check SHA256SUMS
	@sha256sum $(FILES) | cmp - SHA256SUMS

build:
	mkdir -p $@

build/simd: $(SRC) Makefile | build
	$(CC) $(STRICT) -O3 $< -o $@

build/sanitize: $(SRC) Makefile | build
	$(CC) $(STRICT) $(SAN) $< -o $@

native: build/simd
	./build/simd --tables > build/tables
	@grep -v '^counts ' build/tables

python: native
	$(PYTHON) -I -B generate.py
	$(PYTHON) -I -B verify.py --tables build/tables
	$(PYTHON) -I -O -B generate.py
	$(PYTHON) -I -O -B verify.py --tables build/tables
	$(PYTHON) -I -B -W error generate.py
	$(PYTHON) -I -B -W error verify.py --tables build/tables

sanitize: native build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitize --tables > build/sanitized
	cmp build/tables build/sanitized

bench: build/simd
	./build/simd --bench

regen:
	$(PYTHON) -I -B -W error generate.py --write
	$(MAKE) manifest

manifest:
	sha256sum $(FILES) > SHA256SUMS

clean:
	rm -f build/simd build/sanitize build/tables build/sanitized
