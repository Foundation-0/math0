export OMP_NUM_THREADS := 1

STRICT = -std=c11 -Wall -Wextra -Werror -Wpedantic
SANITIZE = -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
           -fno-omit-frame-pointer -fno-pie -no-pie
SRC = native/kernels.c native/verify.c
HEADERS = native/dec.h native/kernel.inc
DATA = data/basis.jsonl data/complexes.jsonl data/exceptions.jsonl

.PHONY: check python native sanitize bench clean regenerate hashes

check: hashes python sanitize bench

hashes:
	sha256sum --check --strict SHA256SUMS
	@sha256sum $(DATA) | cmp SHA256SUMS -

.build:
	mkdir -p $@

.build/dec: $(SRC) $(HEADERS) Makefile | .build
	$(CC) $(STRICT) -O3 -fno-tree-vectorize $(SRC) -o $@

.build/dec-san: $(SRC) $(HEADERS) Makefile | .build
	$(CC) $(STRICT) $(SANITIZE) $(SRC) -o $@

native: .build/dec
	./.build/dec

bench: .build/dec
	./.build/dec --bench

sanitize: .build/dec-san
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./.build/dec-san

# Rebuild separately so a failed check never writes the reference data.
define generate
python3 $$flags dec.py > .build/complexes.jsonl && \
python3 $$flags dec.py --basis > .build/basis.jsonl && \
python3 $$flags exceptions_gen.py > .build/exceptions.jsonl
endef

python: | .build
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "python3 $$flags"; \
		$(generate) || exit 1; \
		for file in $(DATA); do cmp "$$file" ".build/$${file#data/}"; done; \
		python3 $$flags verify.py; \
		python3 $$flags projectors.py; \
		python3 $$flags exceptions_verify.py; \
	done

regenerate: | .build
	@set -eu; flags='-I -B -W error'; $(generate) || exit 1
	mkdir -p data
	cp $(DATA:data/%=.build/%) data/
	sha256sum $(DATA) > SHA256SUMS

clean:
	$(RM) .build/dec .build/dec-san $(DATA:data/%=.build/%)
