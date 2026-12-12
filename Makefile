SHELL := /bin/sh
export OMP_NUM_THREADS := 1
export CUDA_VISIBLE_DEVICES :=
export TMPDIR := $(CURDIR)/build/tmp
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1
PY := python3 -I -B -W error
CFLAGS := -std=c11 -Wall -Wextra -Werror
SAN := -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-pie -no-pie
SRC := c/verify.c $(wildcard c/*.h)
DATA := data/certificates.jsonl

.PHONY: all check regen parity audit bench demo test manifest clean
all: build/verify build/verify-san
build/tmp:
	mkdir -p $@
build/verify: $(SRC) | build/tmp
	$(CC) $(CFLAGS) -O3 $< -o $@
build/verify-san: $(SRC) | build/tmp
	$(CC) $(CFLAGS) $(SAN) $< -o $@
regen: | build/tmp
	$(PY) python/generate.py > build/regenerated.jsonl
	$(PY) python/verify.py build/regenerated.jsonl
	mv build/regenerated.jsonl $(DATA)
parity: all
	$(PY) python/generate.py > build/regenerated.jsonl
	cmp $(DATA) build/regenerated.jsonl
	$(PY) scripts/parity.py
test: parity
	$(PY) scripts/crosscheck.py
build/limits-san: scripts/limits.c c/common.h | build/tmp
	$(CC) $(CFLAGS) $(SAN) $< -o $@
audit: all build/limits-san
	$(PY) scripts/mutate.py
bench: all
	$(PY) scripts/benchmark.py
demo:
	$(PY) scripts/binary64.py
check: test audit
	sha256sum -c SHA256SUMS
manifest:
	git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
clean:
	rm -rf build
