override export OMP_NUM_THREADS := 1
PYTHON ?= python3
C11 := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SOURCES := $(wildcard native/*.c)
INPUTS := $(SOURCES) $(wildcard native/*.h native/*.inc) Makefile

.NOTPARALLEL:
.PHONY: check python generate native sanitize bench clean

check: python native sanitize bench

generate:
	$(PYTHON) -I -B -W error generate.py

python:
	sha256sum --check SHA256SUMS
	@set -e; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$mode"; \
		$(PYTHON) $$mode generate.py --check; \
		$(PYTHON) $$mode verify.py; \
		$(PYTHON) $$mode mutate.py; \
	done

build:
	mkdir -p $@

build/verify: $(INPUTS) | build
	$(CC) $(C11) -O3 -fno-tree-vectorize $(SOURCES) -o $@

build/sanitized: $(INPUTS) | build
	$(CC) $(C11) $(SAN) $(SOURCES) -o $@

native: build/verify
	./$<
	$(PYTHON) -I -B -W error verify.py --native $<

sanitize: build/sanitized
	./$<
	$(PYTHON) -I -B -W error verify.py --native $<

bench: build/verify
	./$< --bench

clean:
	rm -f build/verify build/sanitized
