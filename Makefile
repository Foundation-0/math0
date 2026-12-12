export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export LC_ALL := C
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1:quarantine_size_mb=8
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

CC := gcc
export CC
PY := python3 -I -B -W error
CFLAGS := -std=c11 -Wall -Wextra -Werror
SAN := -O1 -g1 -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
MAIN := csrc/elliptic_cert.c
HEADERS := $(wildcard csrc/*.h)
EDIT := build/instrumented/elliptic_cert.c
CERT := certificates/elliptic.cert

.NOTPARALLEL:
.PHONY: all check verify replay hashes test mutations bench clean
all: build/verify

build:
	mkdir -p $@

build/verify: $(MAIN) $(HEADERS) Makefile | build
	$(CC) $(CFLAGS) -O3 $(MAIN) -o $@

build/verify-san: $(MAIN) $(HEADERS) Makefile | build
	$(CC) $(CFLAGS) $(SAN) $(MAIN) -o $@

$(EDIT): $(MAIN) $(HEADERS) tests/mutate.py $(wildcard tests/*edits.py) Makefile | build
	$(PY) tests/mutate.py --prepare

build/mutant: $(EDIT)
	$(CC) $(CFLAGS) -O3 $(EDIT) -o $@

build/mutant-san: $(EDIT)
	$(CC) $(CFLAGS) $(SAN) $(EDIT) -o $@

verify: build/verify
	$(PY) run.py $(CERT)
	build/verify $(CERT)

hashes:
	sha256sum -c SHA256SUMS

replay: build/verify build/verify-san
	$(PY) tests/replay.py

test: replay
	$(PY) tests/identities.py
	$(PY) tests/finite_extra.py
	$(PY) tests/reduction.py

mutations: build/mutant build/mutant-san
	$(PY) tests/mutate.py

check: hashes test mutations

bench: build/verify build/verify-san
	$(PY) tests/bench.py

clean:
	rm -rf build
