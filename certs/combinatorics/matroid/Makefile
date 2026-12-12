export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1:quarantine_size_mb=8
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1
export LC_ALL := C
WARN = -std=c11 -Wall -Wextra -Werror
SAN = -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
PY = python3 -I -B -W error
SRC = csrc/matroid_cert.c csrc/core.h csrc/rigidity.h csrc/tutte.h csrc/controls.h

.PHONY: all check clean replay mutants bench
.NOTPARALLEL:
all: build/matroid_cert

build:
	mkdir -p build

build/matroid_cert: $(SRC) | build
	$(CC) $(WARN) -O3 $< -o $@

build/sanitized: $(SRC) | build
	$(CC) $(WARN) $(SAN) $< -o $@

build/operators.c: tests/operators.py csrc/core.h | build
	$(PY) tests/operators.py generate > $@

build/faults: build/operators.c
	$(CC) $(WARN) -O3 $< -o $@

build/faults-san: build/operators.c
	$(CC) $(WARN) $(SAN) $< -o $@

replay: build/matroid_cert build/sanitized
	$(PY) tests/replay.py

mutants: build/matroid_cert build/sanitized build/faults build/faults-san
	$(PY) tests/operators.py
	$(PY) tests/mutations.py

bench: build/matroid_cert build/sanitized
	$(PY) tests/bench.py

check: replay mutants
	$(PY) tests/small.py
	sha256sum -c SHA256SUMS

clean:
	rm -rf build
