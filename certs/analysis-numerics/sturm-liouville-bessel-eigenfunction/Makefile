override export OMP_NUM_THREADS := 1
PYTHON ?= python3
WARN := -std=c11 -Wall -Wextra -Werror -Wpedantic
OPT := -O3 -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
SOURCES := native/engine.c $(wildcard native/*.h)
ENGINE := build/engine
CHECK := verify.py --engine $(ENGINE)

.PHONY: check native python sanitize bench regenerate clean
check: python native sanitize

python: $(ENGINE)
	$(PYTHON) -I -B $(CHECK)
	$(PYTHON) -I -O -B $(CHECK)
	$(PYTHON) -I -B -W error $(CHECK)

native: $(ENGINE)
	$(ENGINE) --check

sanitize: build/sanitized
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 $< --check

bench: $(ENGINE)
	$(ENGINE) --bench

regenerate: $(ENGINE)
	$(PYTHON) -I -B -W error $(CHECK) --write

build:
	mkdir -p $@

$(ENGINE): $(SOURCES) Makefile | build
	$(CC) $(WARN) $(OPT) $< -o $@

build/sanitized: $(SOURCES) Makefile | build
	$(CC) $(WARN) $(SAN) $< -o $@

clean:
	rm -f $(ENGINE) build/sanitized
