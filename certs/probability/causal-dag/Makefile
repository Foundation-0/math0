CC = gcc
PY = python3 -I -O -B -W error
BASE = -std=c11 -Wall -Wextra -Werror
RELEASE = $(BASE) -O3
SAN = $(BASE) -O3 -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all -no-pie
SOURCES = c/verify.c $(wildcard c/*.h)

export OMP_NUM_THREADS := 1
export CUDA_VISIBLE_DEVICES :=
export TMPDIR := $(CURDIR)/.build
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1
export CC

.PHONY: all check verify corpus sweep boundary mutate bench hygiene manifest hashes clean
all: verify

.build:
	mkdir -p $@

.build/verify: $(SOURCES) Makefile | .build
	$(CC) $(RELEASE) c/verify.c -o $@

.build/verify-san: $(SOURCES) Makefile | .build
	$(CC) $(SAN) c/verify.c -o $@

.build/graph-sweep: tests/graph_sweep.c $(SOURCES) Makefile | .build
	$(CC) $(SAN) $< -o $@

.build/iv-sweep: tests/iv_sweep.c $(SOURCES) Makefile | .build
	$(CC) $(SAN) $< -o $@

.build/exact: tests/exact.c $(SOURCES) Makefile | .build
	$(CC) $(RELEASE) $< -o $@

.build/exact-san: tests/exact.c $(SOURCES) Makefile | .build
	$(CC) $(SAN) $< -o $@

corpus: | .build
	$(PY) python/generate.py > .build/corpus.txt
	cmp certs/corpus.txt .build/corpus.txt

verify: corpus .build/verify .build/verify-san
	$(PY) tests/parity.py

sweep: .build/graph-sweep .build/iv-sweep
	$(PY) tests/graph_sweep.py .build/graph-sweep
	$(PY) tests/iv_sweep.py .build/iv-sweep

boundary: .build/exact .build/exact-san
	$(PY) tests/exact.py .build/exact .build/exact-san

mutate: .build/verify .build/verify-san
	$(PY) tests/mutate.py

.build/measure: tests/measure.c Makefile | .build
	$(CC) $(RELEASE) $< -o $@

bench: .build/verify .build/measure
	$(PY) tests/bench.py

hygiene:
	$(PY) tests/hygiene.py

check: hygiene verify sweep boundary mutate hashes

manifest: | .build
	git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > .build/sums
	mv .build/sums SHA256SUMS

hashes:
	sha256sum -c SHA256SUMS

clean:
	rm -rf .build
