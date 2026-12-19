NATIVE := build/native
STRICT_C := -std=c11 -pedantic-errors -Wall -Wextra -Wconversion -Wshadow -Werror \
            -Wstrict-prototypes -Wmissing-prototypes -fno-tree-vectorize
CHECK_C := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
           -fno-omit-frame-pointer -fno-pie
PARTS := check.o scalar.o avx2.o avx512f.o
FAST_PARTS := $(addprefix $(NATIVE)/fast/,$(PARTS))
SAFE_PARTS := $(addprefix $(NATIVE)/safe/,$(PARTS))

.PHONY: native-check benchmark
native-check: $(NATIVE)/checked $(NATIVE)/optimised
	OMP_NUM_THREADS=1 ASAN_OPTIONS=detect_leaks=1 $(NATIVE)/checked
	OMP_NUM_THREADS=1 $(NATIVE)/optimised --benchmark

benchmark: $(NATIVE)/optimised
	OMP_NUM_THREADS=1 $(NATIVE)/optimised --benchmark

$(NATIVE)/reference.h: native/reference.py certificates/bernoulli.json
	mkdir -p $(@D)
	python3 -I -B -W error $< $@.tmp
	mv $@.tmp $@

$(NATIVE)/optimised: $(FAST_PARTS)
	$(CC) $^ -o $@

$(NATIVE)/checked: $(SAFE_PARTS)
	$(CC) $(CHECK_C) -no-pie $^ -o $@

$(FAST_PARTS): MODE := -O3
$(SAFE_PARTS): MODE := $(CHECK_C)
$(NATIVE)/fast/avx2.o $(NATIVE)/safe/avx2.o: ISA := -mavx2 -DUSE_AVX2
$(NATIVE)/fast/avx512f.o $(NATIVE)/safe/avx512f.o: ISA := -mavx512f -DUSE_AVX512F

$(NATIVE)/%/check.o: native/check.c native/engine.h $(NATIVE)/reference.h native/native.mk
	mkdir -p $(@D)
	$(CC) $(STRICT_C) $(MODE) -I$(NATIVE) -c $< -o $@

$(filter-out %/check.o,$(FAST_PARTS) $(SAFE_PARTS)): native/kernel.c native/engine.h native/native.mk
	mkdir -p $(@D)
	$(CC) $(STRICT_C) $(MODE) $(ISA) -c $< -o $@
