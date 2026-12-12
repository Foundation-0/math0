export CUDA_VISIBLE_DEVICES :=
export WEIGHTS := 0
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

PYTHON ?= python3
CFLAGS_COMMON := -std=c11 -Wall -Wextra -Werror
C_SOURCE := csrc/positivity_cert.c
FAST := build/positivity_cert
SAN := build/positivity_cert_san
PY := $(PYTHON) -I -B

.PHONY: all unit gates check verify replay bench clean
all: $(FAST)

build:
	mkdir -p $@

$(FAST): $(C_SOURCE) | build
	$(CC) $(CFLAGS_COMMON) -O3 $< -o $@

$(SAN): $(C_SOURCE) | build
	$(CC) $(CFLAGS_COMMON) -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-pie -no-pie $< -o $@

unit:
	$(PY) tests/run.py unit
	$(PY) -O tests/run.py unit
	$(PY) -W error tests/run.py unit
	$(PY) -O -W error tests/run.py unit

gates: $(FAST) $(SAN)
	$(PY) -W error tests/run.py gates $(FAST) $(SAN)

verify:
	sha256sum -c SHA256SUMS

check: verify unit gates

replay: verify
	$(PY) -W error tests/replay.py

bench: $(FAST)
	$(PY) -W error tests/bench.py $(FAST)

clean:
	rm -f $(FAST) $(SAN)
	@if test -d build; then rmdir build; fi
