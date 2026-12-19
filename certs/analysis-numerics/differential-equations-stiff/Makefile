.NOTPARALLEL:
export WEIGHTS := 0
export OMP_NUM_THREADS := 1
export PYTHONDONTWRITEBYTECODE := 1
PYTHON ?= python3
STRICT = -std=c11 -O3 -Wall -Wextra -Werror
SAN = -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
KERNEL = csrc/stiff.c csrc/stiff.h csrc/vector.inc
SCRIPTS = $(sort $(wildcard src/*.py tests/*.py))

.PHONY: all test verify parity sanitize bench regenerate checksum manifest clean
all: build/libstiff.so build/verify build/check build/bench

build:
	mkdir -p $@

build/libstiff.so: $(KERNEL) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) -fPIC -shared csrc/stiff.c -o $@

build/verify: csrc/verify.c | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $< -o $@

build/check: csrc/check.c $(KERNEL) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) csrc/stiff.c $< -o $@

build/bench: csrc/bench.c $(KERNEL) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) csrc/stiff.c $< -o $@

build/san-check: csrc/check.c $(KERNEL) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $(SAN) csrc/stiff.c $< -o $@

build/san-verify: csrc/verify.c | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $(SAN) $< -o $@

verify: build/verify build/check
	$(PYTHON) -I -B src/certify.py
	./build/verify >/dev/null
	./build/check

parity: build/verify build/libstiff.so
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		for file in $(SCRIPTS); do \
			echo "$(PYTHON) $$flags $$file"; \
			$(PYTHON) $$flags "$$file"; \
		done; \
	done

sanitize: build/san-check build/san-verify
	./build/san-check
	./build/san-verify >/dev/null

test: verify parity sanitize checksum

bench: build/bench
	./build/bench

regenerate:
	$(PYTHON) -I -B src/certify.py --write

manifest: | build
	git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum >build/manifest
	mv build/manifest SHA256SUMS

checksum: | build
	sha256sum -c SHA256SUMS
	@if git ls-files --error-unmatch SHA256SUMS >/dev/null 2>&1; then \
		git ls-files -- ':!SHA256SUMS' | LC_ALL=C sort >build/tracked; \
		cut -c67- SHA256SUMS | diff -u build/tracked -; \
	fi

clean:
	rm -rf build
