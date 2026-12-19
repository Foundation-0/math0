export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export ASAN_OPTIONS := halt_on_error=1:detect_leaks=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1
PYTHON ?= python3
PY := $(PYTHON) -I -B -W error
CFLAGS := -std=c11 -Wall -Wextra -Werror
FAST := build/tropical_cert
SAN := build/tropical_cert_san
CSRC := csrc/tropical_cert.c csrc/geometry.h
.NOTPARALLEL:
.PHONY: all check clean unit parity mutations verify replay bench

all: $(FAST)

build:
	mkdir -p $@

$(FAST): $(CSRC) | build
	$(CC) $(CFLAGS) -O3 $< -o $@

$(SAN): $(CSRC) | build
	$(CC) $(CFLAGS) -O1 -g -fsanitize=address,undefined -fno-pie -no-pie -fno-omit-frame-pointer $< -o $@

unit:
	$(PY) tests/run.py unit

parity: $(FAST) $(SAN)
	$(PY) tests/run.py parity

mutations: $(FAST) $(SAN)
	$(PY) tests/run.py mutations

verify:
	sha256sum -c SHA256SUMS

check: verify unit parity mutations

replay: verify
	$(PY) tests/replay.py

bench: $(FAST)
	$(PY) tests/run.py bench

clean:
	rm -f $(FAST) $(SAN) build/examples.bin build/parity.bin build/mutations.bin
