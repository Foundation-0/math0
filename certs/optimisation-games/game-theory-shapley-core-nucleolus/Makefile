export OMP_NUM_THREADS := 1
PYTHON ?= python3
CC ?= cc
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fno-pie -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all
SOURCES := native/verify.c native/scalar.c native/simd.c
HEADERS := native/engine.h native/lanes.inc
DATA := data/games.jsonl data/nucleoli.jsonl data/drift.jsonl

.PHONY: check python native sanitize bench regenerate clean
check: python native sanitize

python:
	sha256sum -c SHA256SUMS
	$(PYTHON) -I -B -W error generate.py --check
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py

regenerate:
	$(PYTHON) -I -B -W error generate.py

build:
	mkdir -p build

build/cases.txt: export.py permutations.py core.py $(DATA) | build
	$(PYTHON) -I -B -W error export.py > $@.tmp
	mv $@.tmp $@

build/verify: $(SOURCES) $(HEADERS) | build
	$(CC) $(STRICT) -O3 -fno-tree-vectorize $(SOURCES) -o $@

build/sanitized: $(SOURCES) $(HEADERS) | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

native: build/verify build/cases.txt
	./build/verify build/cases.txt --bench
	$(PYTHON) -I -B -W error corrupt_native.py build/verify build/cases.txt

sanitize: build/sanitized build/cases.txt
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitized build/cases.txt

bench: build/verify build/cases.txt
	./build/verify build/cases.txt --bench

clean:
	rm -rf build
