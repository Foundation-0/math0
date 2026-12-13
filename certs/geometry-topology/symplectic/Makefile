export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export ASAN_OPTIONS := quarantine_size_mb=16:thread_local_quarantine_size_kb=128:halt_on_error=1
export PYTHONDONTWRITEBYTECODE := 1

SOURCES = csrc/symplectic_cert.c csrc/exact.h csrc/quantum.h csrc/flow.h
CFLAGS = -std=c11 -Wall -Wextra -Werror
SAN = -O1 -g1 -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
.NOTPARALLEL:
.PHONY: all check clean
all: build/verify build/sanitize

build/verify: $(SOURCES)
	mkdir -p build
	$(CC) $(CFLAGS) -O3 $< -o $@

build/sanitize: $(SOURCES)
	mkdir -p build
	$(CC) $(CFLAGS) $(SAN) $< -o $@

check:
	python3 -I -B -W error tests/check.py
	sha256sum -c SHA256SUMS

clean:
	rm -rf build
