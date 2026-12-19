override export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
RELEASE := -O3 -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
SOURCES := native/check.c native/engine.c native/bench.c
HEADERS := native/engine.h native/vector.inc
DATA := data/drift.jsonl data/graphs.jsonl data/kernels.txt

.PHONY: check python native sanitize bench regenerate clean
.NOTPARALLEL:

check: python native sanitize bench

build:
	mkdir -p build

build/native: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(RELEASE) $(SOURCES) -o $@

build/sanitize: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

native: build/native
	build/native data/kernels.txt

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 build/sanitize data/kernels.txt

bench: build/native
	build/native --bench

python: | build
	sha256sum $(DATA) | cmp SHA256SUMS -
	sha256sum --check SHA256SUMS
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags generate.py > build/graphs.jsonl; \
		$(PYTHON) $$flags generate.py --kernels > build/kernels.txt; \
		cmp build/graphs.jsonl data/graphs.jsonl; \
		cmp build/kernels.txt data/kernels.txt; \
		$(PYTHON) $$flags verify.py; \
		$(PYTHON) $$flags drift.py; \
	done

regenerate: | build
	$(PYTHON) -I -B -W error generate.py > build/graphs.jsonl
	$(PYTHON) -I -B -W error generate.py --kernels > build/kernels.txt
	cp build/graphs.jsonl build/kernels.txt data/
	$(PYTHON) -I -B -W error drift.py --generate
	$(PYTHON) -I -B -W error verify.py --write-report
	sha256sum $(DATA) > SHA256SUMS

clean:
	rm -rf build
