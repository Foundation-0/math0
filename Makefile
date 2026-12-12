export CUDA_VISIBLE_DEVICES :=
CFLAGS := -std=c11 -Wall -Wextra -Werror
SOURCES := c/verify.c c/polynomial.h c/signing.h

.PHONY: all check replay clean
all: build/verify

build/verify: $(SOURCES)
	mkdir -p build
	gcc $(CFLAGS) -O3 c/verify.c -o $@

build/sanitize: $(SOURCES)
	mkdir -p build
	gcc $(CFLAGS) -O1 -g1 -fno-omit-frame-pointer -no-pie \
	    -fsanitize=address,undefined -fno-sanitize-recover=all c/verify.c -o $@

replay:
	python3 -I -B tests/replay.py

check: replay
	sha256sum -c SHA256SUMS

clean:
	rm -rf build
