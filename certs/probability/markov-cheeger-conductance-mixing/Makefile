override export OMP_NUM_THREADS := 1
export ASAN_OPTIONS := halt_on_error=1:detect_leaks=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1
PYTHON ?= python3
PY := $(PYTHON) -I -B -W error
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic -ffp-contract=off -Isrc
OPT := -O3 -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
SOURCES := src/check.c src/scalar.c src/vector.c src/graphs.c src/rounding.c
HEADERS := src/vector.inc src/walk.h
FILES := certs/graphs.json certs/examples.json certs/batch.sha256

.NOTPARALLEL:
.DELETE_ON_ERROR:
.PHONY: check python regenerate native sanitize mutations bench clean
check: python native sanitize mutations bench

build/certs:
	mkdir -p $@

build/batch.bin: oracle.py tests/regenerate.py | build/certs
	$(PY) tests/regenerate.py
	sha256sum --check certs/batch.sha256

python: | build/certs
	sha256sum --check SHA256SUMS
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags tests/regenerate.py; \
		for file in $(FILES) SHA256SUMS; do cmp "$$file" "build/$$file"; done; \
		sha256sum --check certs/batch.sha256; \
		$(PYTHON) $$flags crosscheck.py; \
		$(PYTHON) $$flags tests/mutate_python.py; \
	done

regenerate: | build/certs
	$(PY) tests/regenerate.py
	cp $(addprefix build/,$(FILES)) certs/
	cp build/SHA256SUMS .
	$(PY) crosscheck.py

build/release: $(SOURCES) $(HEADERS) Makefile | build/certs
	$(CC) $(STRICT) $(OPT) $(SOURCES) -o $@

build/sanitized: $(SOURCES) $(HEADERS) Makefile | build/certs
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

native: build/release build/batch.bin
	build/release build/batch.bin
	$(PY) tests/invalid.py build/release

sanitize: build/sanitized build/batch.bin
	build/sanitized build/batch.bin
	$(PY) tests/invalid.py build/sanitized

build/mutants.c: tests/mutants.py src/scalar.c src/vector.c src/vector.inc src/rounding.c | build/certs
	$(PY) tests/mutants.py > $@

build/mutate-opt: $(SOURCES) $(HEADERS) build/mutants.c Makefile
	$(CC) $(STRICT) $(OPT) -DMUTATION_TEST $(SOURCES) build/mutants.c -o $@

build/mutate-san: $(SOURCES) $(HEADERS) build/mutants.c Makefile
	$(CC) $(STRICT) $(SAN) -DMUTATION_TEST $(SOURCES) build/mutants.c -o $@

mutations: build/mutate-opt build/mutate-san build/batch.bin
	build/mutate-opt build/batch.bin
	build/mutate-san build/batch.bin

bench: build/release build/batch.bin
	build/release build/batch.bin --bench

clean:
	rm -rf build
