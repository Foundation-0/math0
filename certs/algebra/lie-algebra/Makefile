CC ?= cc
PYTHON = python3 -I -B
SOURCES = c/main.c c/roots.c c/reps.c c/sha256.c
CFLAGS = -std=c11 -O3 -Wall -Wextra -Werror
SAN = -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all -no-pie
export AUDIT_CC = $(CC)
export AUDIT_FLAGS = $(CFLAGS)
export AUDIT_SAN = $(SAN)
export OMP_NUM_THREADS = 1
export CUDA_VISIBLE_DEVICES =
export TMPDIR := $(CURDIR)/.build
export ASAN_OPTIONS = halt_on_error=1:detect_leaks=1
export UBSAN_OPTIONS = halt_on_error=1

.PHONY: all check parity mutate bench regenerate manifest clean

all: .build/verify .build/verify-san

.build:
	mkdir -p $@

.build/verify: $(SOURCES) c/check.h | .build
	$(CC) $(CFLAGS) $(SOURCES) -o $@

.build/verify-san: $(SOURCES) c/check.h | .build
	$(CC) $(CFLAGS) $(SAN) $(SOURCES) -o $@

parity: all
	$(PYTHON) tests/audit.py parity

mutate: all
	$(PYTHON) tests/audit.py mutate

.build/measure: tests/measure.c | .build
	$(CC) $(CFLAGS) $< -o $@

bench: all .build/measure
	$(PYTHON) tests/audit.py bench

check: parity mutate
	sha256sum -c SHA256SUMS

regenerate: | .build
	$(PYTHON) python/verify.py --generate > .build/lie.cert
	mv .build/lie.cert corpus/lie.cert

manifest:
	git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS

clean:
	rm -rf .build
