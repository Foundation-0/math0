export OMP_NUM_THREADS := 1
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SANITIZE := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
ENGINE := native/check.c
SOURCES := $(wildcard native/*.c)
HEADERS := $(wildcard native/*.h native/*.inc)

.PHONY: check python native sanitize bench regenerate clean
.NOTPARALLEL: check

check: python native sanitize bench

python: build/libtableaux.so
	sha256sum -c SHA256SUMS
	python3 -I -B verify.py --native > build/isolated.txt
	cat build/isolated.txt
	python3 -I -O -B verify.py --native > build/optimized.txt
	python3 -I -B -W error verify.py --native > build/strict.txt
	cmp build/isolated.txt build/optimized.txt
	cmp build/isolated.txt build/strict.txt

native: build/tableaux
	./build/tableaux

sanitize: build/sanitized
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitized

bench: build/tableaux
	./build/tableaux --bench

regenerate:
	python3 -I -B -W error verify.py --write

build/libtableaux.so: $(ENGINE) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O3 -fPIC -shared $(ENGINE) -o $@

build/tableaux: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O3 $(SOURCES) -o $@

build/sanitized: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SANITIZE) $(SOURCES) -o $@

build:
	mkdir -p $@

clean:
	$(RM) build/tableaux build/sanitized build/libtableaux.so
	$(RM) build/isolated.txt build/optimized.txt build/strict.txt
