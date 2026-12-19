.NOTPARALLEL:
.DELETE_ON_ERROR:
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
PYTHON ?= python3
STRICT := -std=c11 -O3 -Wall -Wextra -Werror
SAN := -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
KERNEL := csrc/matroid.c csrc/matroid.h csrc/simd.inc
SELFTEST := csrc/matroid.c csrc/selftest.c
RUN := $(PYTHON) -I -B
DATA := data/certificates.jsonl

.PHONY: all native check verify test r4 sanitize bench audit sums manifest clean
all: check

build:
	mkdir -p $@

build/libmatroid.so: $(KERNEL) Makefile | build
	$(CC) $(STRICT) -fPIC -shared csrc/matroid.c -o $@

build/selftest: $(KERNEL) csrc/selftest.c Makefile | build
	$(CC) $(STRICT) $(SELFTEST) -o $@

build/selftest-scalar: $(KERNEL) csrc/selftest.c Makefile | build
	$(CC) $(STRICT) -DMG_SCALAR_ONLY $(SELFTEST) -o $@

build/selftest-san: $(KERNEL) csrc/selftest.c Makefile | build
	$(CC) $(STRICT) $(SAN) $(SELFTEST) -o $@

build/check: csrc/check.c Makefile | build
	$(CC) $(STRICT) $< -o $@

build/check-san: csrc/check.c Makefile | build
	$(CC) $(STRICT) $(SAN) $< -o $@

native: build/libmatroid.so build/check build/selftest build/selftest-scalar

verify: build/check
	$(RUN) verify.py
	$(RUN) verify.py --native > build/tables.bin
	build/check < build/tables.bin

test: native
	$(RUN) -m unittest discover -s tests

r4: native
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags verify.py --emit > build/replay.jsonl; \
		cmp $(DATA) build/replay.jsonl; \
		$(PYTHON) $$flags -m unittest discover -s tests; \
	done

sanitize: build/selftest-san build/check-san
	build/selftest-san
	$(RUN) verify.py --native > build/tables.bin
	build/check-san < build/tables.bin

check: sums verify r4 sanitize
	build/selftest
	build/selftest-scalar

bench: build/libmatroid.so
	$(RUN) tests/benchmark.py --time

audit: native
	"$(HOME)/.local/bin/aletheia" audit-check . --scripts verify.py src/matroid/*.py tests/*.py --json

sums:
	sha256sum -c SHA256SUMS

manifest: | build
	git ls-files -z -- . ':!SHA256SUMS' > build/tracked
	xargs -0 sha256sum < build/tracked > build/manifest
	mv build/manifest SHA256SUMS

clean:
	rm -rf build
