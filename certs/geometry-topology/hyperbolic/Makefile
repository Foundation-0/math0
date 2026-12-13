CC = gcc
export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
CFLAGS = -std=c11 -Wall -Wextra -Werror
SANFLAGS = -O1 -fno-omit-frame-pointer -fno-inline -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all
SRC = csrc/hyperbolic_cert.c
HEADERS = $(wildcard csrc/*.h)
.PHONY: all check clean
all: build/hyperbolic_cert
build:
	mkdir -p build
build/hyperbolic_cert: $(SRC) $(HEADERS) | build
	$(CC) $(CFLAGS) -O3 $(SRC) -o $@
build/sanitized: $(SRC) $(HEADERS) | build
	$(CC) $(CFLAGS) $(SANFLAGS) $(SRC) -o $@
check: all build/sanitized
	python3 -I -B -W error tests/replay.py
	sha256sum -c SHA256SUMS
clean:
	rm -rf build
