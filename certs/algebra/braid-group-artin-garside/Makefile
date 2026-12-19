export OMP_NUM_THREADS := 1
PYTHON ?= python3
CC ?= cc
STRICT = -std=c11 -Wall -Wextra -Werror -Wpedantic -fno-tree-vectorize
SANITIZE = -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all
SOURCES = native/burau.c native/packed.c
HEADERS = native/burau_vector.h

.PHONY: check python native sanitize bench regen clean
.NOTPARALLEL:
check: python native sanitize

python:
	sha256sum -c SHA256SUMS
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py
	$(PYTHON) -I -B mutate.py
	$(PYTHON) -I -O -B mutate.py
	$(PYTHON) -I -B -W error mutate.py

build:
	mkdir -p $@

build/verifier: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) -O3 $(SOURCES) $(LDFLAGS) -lgmp -o $@

build/sanitized: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $(SANITIZE) $(SOURCES) $(LDFLAGS) -lgmp -o $@

native: build/verifier
	./build/verifier

sanitize: build/sanitized
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitized

bench: build/verifier
	./build/verifier --bench

regen:
	$(PYTHON) -I -B -W error generate.py
	sha256sum -c SHA256SUMS

clean:
	$(RM) build/verifier build/sanitized
