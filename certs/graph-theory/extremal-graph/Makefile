export TMPDIR := $(CURDIR)/build
export OMP_NUM_THREADS := 1
export CUDA_VISIBLE_DEVICES :=
export LC_ALL := C

PY := python3 -I -B -W error
STRICT := -std=c11 -Wall -Wextra -Werror
FAST := $(STRICT) -O3
SAN := $(STRICT) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
HEADERS := $(wildcard c/*.h)
export CC FAST SAN

.PHONY: all test check audit bench regenerate manifest checksums clean
all: build/verify

build:
	mkdir -p $@

build/verify: c/verify.c $(HEADERS) | build
	$(CC) $(FAST) $< -o $@

build/verify-san: c/verify.c $(HEADERS) | build
	$(CC) $(SAN) $< -o $@

build/boundary: tests/boundary.c $(HEADERS) | build
	$(CC) $(FAST) $< -o $@

build/boundary-san: tests/boundary.c $(HEADERS) | build
	$(CC) $(SAN) $< -o $@

regenerate: | build
	$(PY) python/verify.py --emit > build/extremal.txt
	mv build/extremal.txt certs/extremal.txt

check: build/verify build/verify-san build/boundary build/boundary-san
	$(PY) tests/check.py

audit: build/verify build/verify-san
	$(PY) tests/mutations.py

test: check audit checksums

build/measure: tests/measure.c | build
	$(CC) $(FAST) $< -o $@

bench: build/verify build/measure
	$(PY) tests/bench.py

manifest:
	git ls-files -z -- . ':!SHA256SUMS' | sort -z | xargs -0 sha256sum > SHA256SUMS

checksums:
	sha256sum -c SHA256SUMS

clean:
	rm -rf build
