export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export CC
PYTHON := python3 -I -B -W error
CFLAGS := -std=c11 -Wall -Wextra -Werror
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie

.PHONY: all check bench verify

all: build/modular_cert build/modular_cert_san

build/modular_cert: csrc/modular_cert.c csrc/series.h
	mkdir -p build
	$(CC) $(CFLAGS) -O3 $< -o $@

build/modular_cert_san: csrc/modular_cert.c csrc/series.h
	mkdir -p build
	$(CC) $(CFLAGS) $(SAN) $< -o $@

verify: all
	$(PYTHON) verify.py
	build/modular_cert
	build/modular_cert_san

check bench:
	sha256sum -c SHA256SUMS
	$(PYTHON) tools/check.py $(if $(filter bench,$@),--bench)
