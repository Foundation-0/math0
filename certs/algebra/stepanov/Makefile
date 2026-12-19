export CUDA_VISIBLE_DEVICES :=
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

CFLAGS := -std=c11 -Wall -Wextra -Werror
CFILES := verifier/main.c verifier/curves.h verifier/kakeya.h verifier/slice_rank.h

.PHONY: all check replay verify generate hashes
.NOTPARALLEL:

all: build/check

build/check: $(CFILES)
	mkdir -p build
	gcc $(CFLAGS) -O3 verifier/main.c -o $@

build/sanitize: $(CFILES)
	mkdir -p build
	gcc $(CFLAGS) -g -O1 -fno-omit-frame-pointer -no-pie \
	    -fsanitize=address,undefined -fno-sanitize-recover=all verifier/main.c -o $@

generate:
	python3 -I -B run.py generate

replay:
	python3 -I -B run.py replay

verify: build/check
	python3 -I -B run.py verify certificates/*.json
	@set -e; for f in certificates/*.json; do ./build/check "$$f" >/dev/null; done
	@echo 'C verification complete'

hashes:
	sha256sum -c SHA256SUMS

check: hashes build/check build/sanitize
	python3 -I -B tests/modes.py
