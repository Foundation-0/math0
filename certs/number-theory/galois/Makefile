export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export LC_ALL := C
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

PY = python3 -I -B
WARN = -ffile-prefix-map="$(CURDIR)"=. -std=c11 -Wall -Wextra -Werror -Icsrc
SAN = -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
PARTS = $(wildcard csrc/*.inc)
BINS = build/galois_cert build/sanitized build/mutant build/mutant-san
.NOTPARALLEL:
.PHONY: all check test mutations replay bench clean

all: build/galois_cert

build:
	mkdir -p build

build/galois_cert: csrc/galois_cert.c $(PARTS) | build
	$(CC) $(WARN) -O3 $< -o $@

build/sanitized: csrc/galois_cert.c $(PARTS) | build
	$(CC) $(WARN) $(SAN) $< -o $@

build/deletions.c: csrc/galois_cert.c tools/mutate.py | build
	$(PY) tools/mutate.py --instrument-c > $@

build/mutant: build/deletions.c $(PARTS)
	$(CC) $(WARN) -O3 $< -o $@

build/mutant-san: build/deletions.c $(PARTS)
	$(CC) $(WARN) $(SAN) $< -o $@

test: build/galois_cert build/sanitized
	@set -eu; for mode in '-B' '-O -B' '-B -W error'; do \
		python3 -I $$mode run.py generate > build/rebuilt.txt; \
		cmp data/proof.txt build/rebuilt.txt; \
		python3 -I $$mode run.py check > build/output.txt; \
		python3 -I $$mode run.py test >> build/output.txt; \
		if [ "$$mode" = "-B" ]; then cp build/output.txt build/python.txt; fi; \
		cmp build/python.txt build/output.txt; \
	done
	@cat build/python.txt
	@build/galois_cert data/proof.txt
	@build/sanitized data/proof.txt

mutations: $(BINS)
	@$(PY) tools/mutate.py > build/mutations.txt
	@set -eu; for mode in '-O -B' '-B -W error'; do \
		python3 -I $$mode tools/mutate.py > build/other.txt; \
		cmp build/mutations.txt build/other.txt; \
	done
	@$(PY) tools/mutate.py --c build/galois_cert build/mutant > build/native.txt
	@cmp build/mutations.txt build/native.txt
	@$(PY) tools/mutate.py --c build/sanitized build/mutant-san > build/sanitized.txt
	@cmp build/mutations.txt build/sanitized.txt
	@cat build/mutations.txt

check: test mutations
	@sha256sum -c SHA256SUMS

replay:
	@$(PY) tools/replay.py

bench: build/galois_cert
	@$(PY) tools/bench.py

clean:
	rm -rf build
