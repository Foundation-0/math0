export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
RELEASE := -O3 -fno-tree-vectorize
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SOURCES := native/kernel.c native/verify.c
HEADERS := native/kernel.h native/vector.inc

.PHONY: check python native sanitize regenerate clean
check: python sanitize native

python:
	sha256sum -c SHA256SUMS
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py

native: build/verify
	$<

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 $< --test

build/verify: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(RELEASE) $(SOURCES) -o $@

build/sanitize: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

build:
	mkdir -p $@

regenerate:
	$(PYTHON) -I -B -W error verify.py --write-data

clean:
	$(RM) build/verify build/sanitize
