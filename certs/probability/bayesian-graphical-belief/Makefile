.DEFAULT_GOAL := check
.NOTPARALLEL:
export OMP_NUM_THREADS := 1
export WEIGHTS := 0

include native.mk

SCRIPTS := $(sort $(wildcard src/*.py tests/*.py))

.PHONY: check test verify regenerate mutations corruptions clean manifest checksums
check: test sanitize checksums

test: native
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "python3 $$flags"; \
		for script in $(SCRIPTS); do python3 $$flags "$$script"; done; \
	done

verify:
	python3 -I -B src/verify.py

regenerate:
	python3 -I -B src/verify.py --write

mutations:
	python3 -I -B tests/mutations.py

corruptions:
	python3 -I -B tests/corruptions.py

checksums:
	sha256sum --strict -c SHA256SUMS
	@if test -e .git; then \
		test "$(git ls-files -- ':!SHA256SUMS')" = "$(cut -c67- SHA256SUMS)" || \
			{ echo "manifest and tracked file lists differ"; exit 1; }; \
	fi

manifest:
	git ls-files -z -- ':!SHA256SUMS' | xargs -0 sha256sum > SHA256SUMS

clean: native-clean
