export OMP_NUM_THREADS := 1
PYTHON := python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fno-pie -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all
SRC := native/kernels.c native/verify.c
HDR := native/kernels.h

.PHONY: check python-check reproduce native-check sanitize bench regenerate clean
.NOTPARALLEL:

check: python-check reproduce native-check sanitize bench

python-check:
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py

reproduce: | build
	$(PYTHON) -I -B -W error generate.py --output build/replay
	diff -r data build/replay

regenerate:
	$(PYTHON) -I -B -W error generate.py

build:
	mkdir -p $@

build/verify: $(SRC) $(HDR) Makefile | build
	$(CC) $(STRICT) -O3 -fno-tree-vectorize $(SRC) -o $@

build/sanitized: $(SRC) $(HDR) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SRC) -o $@

native-check: build/verify
	./build/verify

sanitize: build/sanitized
	ASAN_OPTIONS=halt_on_error=1:detect_leaks=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitized

bench: build/verify
	./build/verify --bench

clean:
	$(RM) -r build
