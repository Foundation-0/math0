PYTHON ?= python3
export OMP_NUM_THREADS := 1

.PHONY: check bench regenerate clean
check:
	$(MAKE) -C native check
	@set -eu; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$mode"; \
		$(PYTHON) $$mode verify.py --native build/engine; \
		$(PYTHON) $$mode generate.py --check; \
		$(PYTHON) $$mode robustness.py; \
	done

bench:
	$(MAKE) -C native bench

regenerate:
	$(PYTHON) -I -B -W error generate.py

clean:
	$(MAKE) -C native clean
