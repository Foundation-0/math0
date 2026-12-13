CC ?= cc
PY := python3 -I -B -W error
CFLAGS := -std=c11 -Wall -Wextra -Werror
SAN := -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all -no-pie
SRC := c/verify.c c/wide.c c/sha256.c c/groups.c c/young.c c/molien.c
HEADERS := c/verify.h c/sha256.h
CORPUS := certs/representation.cert

export CC CFLAGS SAN
export TMPDIR := $(CURDIR)/.build
export OMP_NUM_THREADS := 1
export CUDA_VISIBLE_DEVICES :=

.PHONY: all generate verify test parity audit benchmark manifest check-manifest clean

all: .build/verify .build/verify-san

.build:
	mkdir -p $@

.build/verify: $(SRC) $(HEADERS) | .build
	$(CC) $(CFLAGS) -O3 $(SRC) -o $@

.build/verify-san: $(SRC) $(HEADERS) | .build
	$(CC) $(CFLAGS) $(SAN) $(SRC) -o $@

generate: | .build
	$(PY) python/verify.py --generate .build/new.cert
	mv .build/new.cert $(CORPUS)

verify: .build/verify
	$(PY) python/verify.py $(CORPUS)
	.build/verify $(CORPUS)

parity: all
	$(PY) tests/run.py parity

audit: all
	$(PY) tests/run.py audit

test: parity audit

.build/measure: tests/measure.c | .build
	$(CC) $(CFLAGS) -O3 $< -o $@

benchmark: .build/verify .build/measure
	$(PY) tests/run.py benchmark

manifest:
	git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS

check-manifest:
	sha256sum -c SHA256SUMS

clean:
	rm -rf .build
