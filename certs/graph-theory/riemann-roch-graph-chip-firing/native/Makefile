export OMP_NUM_THREADS := 1
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

STRICT := -std=c11 -Wall -Wextra -Wpedantic -Werror -pedantic-errors -march=x86-64 -fno-tree-vectorize
OPT := $(STRICT) -O3
SAN := $(STRICT) -O1 -g -fno-omit-frame-pointer -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all
CASES := ../certificates/native.txt
PATHS := scalar avx2 avx512f
OBJECTS := $(addprefix build/,$(addsuffix .o,verify $(PATHS)))
FAULTS := transfer degree effective boundary time reduced
MUTANTS := $(foreach p,$(PATHS),$(addprefix build/mutant-$(p)-,$(FAULTS)))

.PHONY: check test bench clean mutations
check: test
	$(MAKE) bench

test: build/verify build/sanitise mutations
	./build/verify $(CASES)
	./build/sanitise $(CASES)

bench: build/verify
	./build/verify --bench

mutations: $(MUTANTS)
	@set -eu; killed=0; for bin in $^; do \
		code=0; ./$$bin $(CASES) >$$bin.log 2>&1 || code=$$?; \
		if test $$code -ne 42 || ! grep -q '^kernel mismatch in ' $$bin.log; then \
			cat $$bin.log; echo "undetected or invalid mutation: $$bin"; exit 1; \
		fi; \
		killed=$$((killed+1)); \
	done; echo "native mutations: $$killed/$(words $(MUTANTS)) killed"

build:
	mkdir -p $@

build/verify: $(OBJECTS)
	$(CC) $(OPT) $^ -o $@

build/sanitise: $(OBJECTS:.o=.san.o)
	$(CC) $(SAN) $^ -o $@

build/verify.o: verify.c engine.h Makefile | build
	$(CC) $(OPT) -c $< -o $@

build/verify.san.o: verify.c engine.h Makefile | build
	$(CC) $(SAN) -c $< -o $@

build/change-%.c: kernel.c mutate.sh | build
	sh mutate.sh $* > $@.tmp
	mv $@.tmp $@

define variant
build/$(1).o: kernel.c engine.h pack.h Makefile | build
	$$(CC) $$(OPT) $(2) -c $$< -o $$@

build/$(1).san.o: kernel.c engine.h pack.h Makefile | build
	$$(CC) $$(SAN) $(2) -c $$< -o $$@

build/mutant-$(1)-%: build/change-%.c $$(filter-out build/$(1).o,$$(OBJECTS)) engine.h pack.h Makefile | build
	@$$(CC) $$(OPT) $(2) -I. $$(filter %.c %.o,$$^) -o $$@
endef

$(eval $(call variant,scalar,-mno-avx))
$(eval $(call variant,avx2,-mavx2))
$(eval $(call variant,avx512f,-mavx512f))

clean:
	rm -rf build
