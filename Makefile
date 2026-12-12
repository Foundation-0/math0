.DEFAULT_GOAL := check
.DELETE_ON_ERROR:
.NOTPARALLEL: check
override export OMP_NUM_THREADS := 1
PYTHON ?= python3
PY := $(PYTHON) -I -B -W error
STRICT := -std=c11 -pedantic-errors -Wall -Wextra -Werror -Wshadow -Wconversion \
          -Wstrict-prototypes -Wmissing-prototypes -Wformat=2 -Wundef
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
       -fno-omit-frame-pointer -fno-pie
ARCH_scalar := -fno-tree-vectorize
ARCH_avx2 := -mavx2
ARCH_avx512 := -mavx512f -mno-avx512dq -mno-avx512vl -mno-avx512bw
SOURCES := check scalar avx2 avx512
HEADERS := native/kernels.h native/simd.h
OPT_OBJECTS := $(addprefix build/opt/,$(addsuffix .o,$(SOURCES)))
SAN_OBJECTS := $(addprefix build/san/,$(addsuffix .o,$(SOURCES)))

.PHONY: check certificates regenerate native-check mutations benchmark clean force

check: certificates native-check mutations benchmark

certificates:
	@set -e; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$mode"; \
		$(PYTHON) $$mode generate.py; \
		$(PYTHON) $$mode verify.py; \
		$(PYTHON) $$mode cancellation.py; \
	done
	sha256sum --strict --check SHA256SUMS

regenerate:
	$(PY) generate.py --write
	$(PY) verify.py

build/vectors.bin: force
	$(PY) native/vectors.py

build/opt/%.o: native/%.c $(HEADERS) Makefile
	@mkdir -p $(@D)
	$(CC) $(STRICT) -O3 $(ARCH_$*) -c $< -o $@

build/san/%.o: native/%.c $(HEADERS) Makefile
	@mkdir -p $(@D)
	$(CC) $(STRICT) $(SAN) $(ARCH_$*) -c $< -o $@

build/opt/check: $(OPT_OBJECTS)
	$(CC) $^ -o $@

build/san/check: $(SAN_OBJECTS)
	$(CC) $(SAN) -no-pie $^ -o $@

native-check: build/vectors.bin build/opt/check build/san/check
	build/opt/check build/vectors.bin
	ASAN_OPTIONS=halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 build/san/check build/vectors.bin

mutations: export SAN := $(SAN)
mutations: export CC := $(CC)
mutations: export STRICT := $(STRICT)
mutations: export ARCH_scalar := $(ARCH_scalar)
mutations: export ARCH_avx2 := $(ARCH_avx2)
mutations: export ARCH_avx512 := $(ARCH_avx512)
mutations: build/vectors.bin build/opt/check build/san/check
	$(PY) mutations.py

benchmark: build/vectors.bin build/opt/check
	build/opt/check build/vectors.bin --bench

clean:
	@test ! -d build || rm -r -- build
