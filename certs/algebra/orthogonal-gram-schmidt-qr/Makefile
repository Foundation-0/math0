export OMP_NUM_THREADS := 1
PY := python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
OPT := -O3 -fno-tree-vectorize
SAN := -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SRC := native/kernels.c native/verify.c
HEADERS := native/kernels.h native/vector.h

.PHONY: check integrity bench sanitize regenerate clean
.NOTPARALLEL:
.DELETE_ON_ERROR:

check: integrity build/native sanitize
	build/native --dump > build/kernels.jsonl
	cmp data/kernels.jsonl build/kernels.jsonl
	$(call verify,-I -B)
	$(call verify,-I -O -B)
	$(call verify,-I -B -W error)
	$(PY) -I -B -W error faults.py "$(CC)" $(STRICT) -O1 -fno-tree-vectorize
	build/native --bench

# Each mode independently regenerates the Python records and checks the files.
define verify
$(PY) $(1) generate.py > build/exact.jsonl
cmp data/exact.jsonl build/exact.jsonl
$(PY) $(1) obstructions.py > build/obstructions.jsonl
cmp data/obstructions.jsonl build/obstructions.jsonl
$(PY) $(1) verify.py
$(PY) $(1) verify_ieee.py
$(PY) $(1) faults.py
endef

build:
	mkdir -p build

build/native: $(SRC) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(OPT) $(SRC) -o $@

build/sanitize: $(SRC) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SRC) -o $@

sanitize: build/sanitize
	ASAN_OPTIONS=halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 build/sanitize

bench: build/native
	build/native --bench

integrity: | build
	sha256sum --strict --check SHA256SUMS
	LC_ALL=C sha256sum data/*.jsonl > build/sums
	cmp SHA256SUMS build/sums

regenerate: build/native
	$(PY) -I -B -W error generate.py > build/exact.jsonl
	$(PY) -I -B -W error obstructions.py > build/obstructions.jsonl
	build/native --dump > build/kernels.jsonl
	mkdir -p data
	cp build/exact.jsonl build/obstructions.jsonl build/kernels.jsonl data/
	LC_ALL=C sha256sum data/*.jsonl > SHA256SUMS

clean:
	$(RM) build/native build/sanitize build/sums build/exact.jsonl build/kernels.jsonl build/obstructions.jsonl
