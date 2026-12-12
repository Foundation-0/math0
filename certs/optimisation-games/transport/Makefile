export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
PYTHON := python3 -I -B
WARN := -std=c11 -Wall -Wextra -Werror

.PHONY: all check replay bench verify hashes clean

all: build/transport_cert

build/transport_cert: csrc/transport_cert.c
	mkdir -p build
	$(CC) $(WARN) -O3 $< -o $@

verify: build/transport_cert
	$(PYTHON) run.py verify certificates/*.ot
	build/transport_cert certificates/*.ot

check:
	$(PYTHON) run.py check

replay:
	$(PYTHON) run.py replay

bench:
	$(PYTHON) run.py bench

hashes:
	sha256sum -c SHA256SUMS

clean:
	rm -f build/transport_cert
