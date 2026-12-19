export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0

CC ?= cc
PYTHON ?= python3
BASE := -std=c11 -Wall -Wextra -Werror
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
OUT := build
SRC := csrc/polytope_cert.c
HEADERS := $(wildcard csrc/*.h)

.PHONY: all quick check test clean replay mutate
.NOTPARALLEL:
all: build/polytope_cert
build:
	mkdir -p build
$(OUT)/polytope_cert: $(SRC) $(HEADERS) | build
	$(CC) $(BASE) -O3 $< -o $@
$(OUT)/sanitized: $(SRC) $(HEADERS) | build
	$(CC) $(BASE) $(SAN) $< -o $@
quick: all
	$(PYTHON) -I -B verify.py
	build/polytope_cert
test:
	$(PYTHON) -I -B -W error tests/invariants.py
replay: all build/sanitized
	$(PYTHON) -I -B -W error tests/replay.py
mutate: all build/sanitized
	$(PYTHON) -I -B -W error tests/mutations.py
check: test replay mutate
	sha256sum -c SHA256SUMS
clean:
	$(PYTHON) -I -B -c 'from pathlib import Path; [Path("build", f).unlink(missing_ok=True) for f in ("polytope_cert", "sanitized")]'
