override export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fno-sanitize-recover=all -fsanitize=address,undefined -no-pie
SOURCES := native/main.c native/check.c native/kernel.c
HEADERS := native/check.h native/kernel.h

.PHONY: check python-check native-check benchmark sanitize regenerate clean
check: python-check native-check sanitize benchmark

build:
	mkdir -p $@

build/native: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O3 $(SOURCES) -o $@

build/sanitize: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

build/native.txt: native_input.py data/forms.jsonl data/systems.jsonl | build
	$(PYTHON) -I -B -W error native_input.py > $@.tmp
	mv $@.tmp $@

python-check: build/native.txt build/native
	sha256sum --strict --check SHA256SUMS
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
	    echo "$(PYTHON) $$flags"; \
	    $(PYTHON) $$flags generate.py --check; \
	    $(PYTHON) $$flags verify.py; \
	    $(PYTHON) $$flags pitfalls.py; \
	    $(PYTHON) $$flags tests/minors.py; \
	    $(PYTHON) $$flags tests/exhaustive.py; \
	    $(PYTHON) $$flags tests/mutations.py; \
	    $(PYTHON) $$flags tests/stream.py; \
	    $(PYTHON) $$flags native_input.py > build/replay.txt; \
	    cmp build/replay.txt build/native.txt; \
	done

native-check: build/native build/native.txt
	build/native < build/native.txt

sanitize: build/sanitize build/native.txt
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 build/sanitize < build/native.txt

benchmark: build/native build/native.txt
	build/native --bench < build/native.txt

regenerate:
	$(PYTHON) -I -B -W error generate.py

clean:
	rm -rf build
