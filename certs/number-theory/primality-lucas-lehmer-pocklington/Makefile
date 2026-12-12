CC ?= cc
PYTHON ?= python3
override export OMP_NUM_THREADS := 1
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all
HEADERS := native/engine.h native/packed.h native/prime.h

.PHONY: all check python native sanitize bench clean regenerate
all: build/native-check build/prime-check build/bounds

build build/san:
	mkdir -p $@

build/%.o: native/%.c $(HEADERS) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) -O3 -c $< -o $@

build/san/%.o: native/%.c $(HEADERS) | build/san
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $(SAN) -c $< -o $@

build/native-check: build/check.o build/engine.o
build/prime-check: build/test_prime.o build/prime.o build/engine.o
build/bounds: build/bounds.o
build/native-check build/prime-check build/bounds:
	$(CC) $(LDFLAGS) $^ -o $@

build/san/native-check: build/san/check.o build/san/engine.o
build/san/prime-check: build/san/test_prime.o build/san/prime.o build/san/engine.o
build/san/bounds: build/san/bounds.o
build/san/native-check build/san/prime-check build/san/bounds:
	$(CC) $(LDFLAGS) $(SAN) -no-pie $^ -o $@

# Replay each mode against the committed bytes. Only regenerate writes data/.
python: build/native-check
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
	    echo "$(PYTHON) $$flags"; \
	    $(PYTHON) $$flags generate.py build/replay; \
	    diff -r data build/replay; \
	    $(PYTHON) $$flags verify.py --fixtures build/vectors.txt; \
	    $(PYTHON) $$flags mutate.py; \
	    $(PYTHON) $$flags native/mutate.py build/native-check; \
	done

native: python build/prime-check build/bounds
	build/native-check build/vectors.txt
	build/prime-check
	build/bounds

sanitize: python build/san/native-check build/san/prime-check build/san/bounds
	build/san/native-check build/vectors.txt
	$(PYTHON) -I -B -W error native/mutate.py build/san/native-check
	build/san/prime-check
	build/san/bounds

bench: build/native-check
	build/native-check --bench

check: native sanitize
	build/native-check --bench
	@echo "make check PASS (OMP_NUM_THREADS=$(OMP_NUM_THREADS))"

regenerate:
	$(PYTHON) -I -B -W error generate.py

clean:
	$(RM) -r build
