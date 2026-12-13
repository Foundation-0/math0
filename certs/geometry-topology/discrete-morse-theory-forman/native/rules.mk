# Include from the repository root. Keep the driver and scalar path at
# the baseline ISA so the feature check runs before any wide instruction.
NATIVE_CFLAGS := -std=c11 -Wall -Wextra -Wpedantic -Werror -Wshadow -Wconversion \
                 -Wstrict-prototypes -Wcast-align=strict -Wformat=2 -Wformat-signedness \
                 -fno-tree-vectorize -Inative -Ibuild
NATIVE_FAST := -O3
NATIVE_SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
              -fno-sanitize-recover=all -no-pie
NATIVE_OBJECTS := engine.o scalar.o avx2.o avx512f.o \
                  broken_scalar.o broken_avx2.o broken_avx512f.o

# One altered operator per routine. Every backend must detect every
# mutation by comparison against the independent expected output.
build/mutants.c: native/kernels.c native/rules.mk
	mkdir -p build
	sed -e 's/j < TERMS;/j < TERMS - 1;/' \
	    -e 's/EQ(degree, SPLAT(1))/EQ(degree, SPLAT(2))/' \
	    -e 's/Word matched = EQ(INPUT(3), b);/Word matched = SPLAT(-1);/' \
	    $< > $@

define native_rules
build/$(1)/engine.o: native/engine.c build/named.h
build/$(1)/scalar.o build/$(1)/avx2.o build/$(1)/avx512f.o: native/kernels.c
build/$(1)/broken_scalar.o build/$(1)/broken_avx2.o build/$(1)/broken_avx512f.o: build/mutants.c

build/$(1)/scalar.o build/$(1)/broken_scalar.o: NATIVE_ISA := -DWIDTH=1
build/$(1)/avx2.o build/$(1)/broken_avx2.o: NATIVE_ISA := -DWIDTH=8 -mavx2
build/$(1)/avx512f.o build/$(1)/broken_avx512f.o: NATIVE_ISA := -DWIDTH=16 -mavx512f

$(addprefix build/$(1)/,$(NATIVE_OBJECTS)): native/kernels.h native/rules.mk
	mkdir -p $$(@D)
	$$(CC) $$(NATIVE_CFLAGS) $$(NATIVE_$(1)) $$(NATIVE_ISA) -DNAME=$$(@F:.o=) -c $$(filter %.c,$$^) -o $$@

build/$(1)/verify: $(addprefix build/$(1)/,$(NATIVE_OBJECTS))
	$$(CC) $$(NATIVE_$(1)) $$^ -o $$@
endef

$(eval $(call native_rules,FAST))
$(eval $(call native_rules,SAN))

.PHONY: native sanitize bench
native: build/FAST/verify
	./$<

sanitize: build/SAN/verify
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./$<

bench: build/FAST/verify
	OMP_NUM_THREADS=1 ./$< --bench
