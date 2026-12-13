export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fno-pie -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all
SOURCES := $(sort $(wildcard native/*.c))
HEADERS := $(wildcard native/*.h)
CHECKERS := tests/reproduce.py identities.py verify.py conics.py obstructions.py tests/native_oracle.py tests/faults.py

.NOTPARALLEL:
.PHONY: check python-check native-check sanitize bench regenerate clean
check: python-check native-check sanitize

build:
	mkdir -p $@

build/geometry: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O3 -fno-tree-vectorize $(SOURCES) -o $@

build/sanitized: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

python-check: build/geometry
	@set -e; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		for script in $(CHECKERS); do $(PYTHON) $$flags $$script; done; \
	done

native-check: bench
	CC="$(CC)" $(PYTHON) -I -B -W error tests/faults.py --native

bench: build/geometry
	./build/geometry --bench

sanitize: build/sanitized
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitized

regenerate:
	$(PYTHON) -I -B generate.py
	$(PYTHON) -I -B generate_conics.py
	$(PYTHON) -I -B generate_obstructions.py
	LC_ALL=C sha256sum data/*.jsonl > SHA256SUMS

clean:
	rm -f build/geometry build/sanitized
