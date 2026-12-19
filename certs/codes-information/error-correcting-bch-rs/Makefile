export OMP_NUM_THREADS := 1
export WEIGHTS := 0
PYTHON ?= python3
CC ?= cc
STRICT := -std=c11 -O3 -Wall -Wextra -Werror
SAN := -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all
KERNEL := csrc/kernels.c csrc/kernels.h
BUILD := build

.NOTPARALLEL:
.DELETE_ON_ERROR:
.PHONY: all libs native test parity sanitize bench check clean manifest hashes regenerate

all: libs $(BUILD)/verify $(BUILD)/kernel_test $(BUILD)/bench
libs: $(BUILD)/kernels.so $(BUILD)/verify.so

$(BUILD):
	mkdir -p $@

$(BUILD)/kernels.so: $(KERNEL) | $(BUILD)
	$(CC) $(STRICT) -fPIC -shared $< -o $@

$(BUILD)/verify.so: csrc/verify.c | $(BUILD)
	$(CC) $(STRICT) -fPIC -shared -DVERIFY_LIBRARY $< -o $@

$(BUILD)/verify: csrc/verify.c | $(BUILD)
	$(CC) $(STRICT) $< -o $@

$(BUILD)/kernel_test: csrc/kernel_test.c $(KERNEL) | $(BUILD)
	$(CC) $(STRICT) $< csrc/kernels.c -o $@

$(BUILD)/portable: csrc/kernel_test.c $(KERNEL) | $(BUILD)
	$(CC) $(STRICT) -DRS_PORTABLE $< csrc/kernels.c -o $@

$(BUILD)/bench: csrc/bench.c $(KERNEL) | $(BUILD)
	$(CC) $(STRICT) $< csrc/kernels.c -o $@

$(BUILD)/verify_san: csrc/verify.c | $(BUILD)
	$(CC) $(STRICT) $(SAN) $< -o $@

$(BUILD)/kernel_san: csrc/kernel_test.c $(KERNEL) | $(BUILD)
	$(CC) $(STRICT) $(SAN) $< csrc/kernels.c -o $@

native: $(BUILD)/verify $(BUILD)/kernel_test $(BUILD)/portable
	./$(BUILD)/verify
	./$(BUILD)/kernel_test
	./$(BUILD)/portable

sanitize: $(BUILD)/verify_san $(BUILD)/kernel_san
	./$(BUILD)/verify_san
	./$(BUILD)/kernel_san

bench: $(BUILD)/bench
	./$(BUILD)/bench

# Every file is runnable in isolation. Compare deterministic stdout between
# modes. The test runner writes its timing statistics to stderr.
parity: libs
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		for file in src/*.py tests/*.py; do \
			base=$(BUILD)/$$(basename "$$file").out; \
			$(PYTHON) $$flags "$$file" > "$$base.new"; \
			if [ "$$flags" = '-I -B' ]; then mv "$$base.new" "$$base"; \
			else cmp "$$base" "$$base.new"; rm "$$base.new"; fi; \
			case "$$file" in src/binary.py) ;; *) cat "$$base" ;; esac; \
		done; \
		$(PYTHON) $$flags src/certify.py --emit > $(BUILD)/derived.jsonl; \
		cmp data/certificates.jsonl $(BUILD)/derived.jsonl; \
	done

test: native parity
check: hashes test sanitize

regenerate: | $(BUILD)
	$(PYTHON) -I -B -W error src/certify.py --emit > $(BUILD)/derived.jsonl
	$(PYTHON) -I -B -W error src/certify.py $(BUILD)/derived.jsonl
	mv $(BUILD)/derived.jsonl data/certificates.jsonl

# Stage new files before computing the inventory. A digest cannot include itself.
manifest: | $(BUILD)
	git ls-files -z -- ':!SHA256SUMS' > $(BUILD)/paths
	xargs -0 sha256sum < $(BUILD)/paths > $(BUILD)/sums
	mv $(BUILD)/sums SHA256SUMS

hashes: | $(BUILD)
	sha256sum --strict -c SHA256SUMS
	@if [ -e .git ]; then \
		git ls-files -- ':!SHA256SUMS' > $(BUILD)/tracked && \
		cut -c67- SHA256SUMS > $(BUILD)/listed && \
		cmp $(BUILD)/tracked $(BUILD)/listed; \
	fi

clean:
	rm -rf $(BUILD)
