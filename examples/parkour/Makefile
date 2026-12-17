# The source-only gates need no Stack or compiler setup.
ifneq ($(filter-out check-layout check-no-local-notation,$(or $(MAKECMDGOALS),all)),)
include ../../common.mk
endif

.PHONY: all deps check check-spec check-layout check-no-local-notation lint check-edits check-required check-deadlock-local check-cond-haskell test-checks verify-source clean

BUILD_EXAMPLE = python3 scripts/build-example.py $(if $(filter 1,$(SCRATCH)),--scratch)

all:
	$(BUILD_EXAMPLE)

MYPY ?= uvx mypy
RUFF ?= uvx ruff
SHELLCHECK ?= shellcheck

check: check-layout lint
	$(MAKE) check-cond-haskell
	$(MAKE) test-checks
	$(MAKE) check-required

check-layout: check-no-local-notation
	python3 scripts/check_layout.py

check-no-local-notation:
	python3 scripts/check_local_notation.py

PYTHON_SOURCES := $(wildcard scripts/*.py)
SHELL_SOURCES := $(addprefix scripts/,check-ghc checked-tool \
	check-counterexample check-counterexample-haskell test-checks.sh test-vc1)
lint:
	$(MYPY) --strict --cache-dir=build/mypy $(PYTHON_SOURCES)
	$(RUFF) check --no-cache $(PYTHON_SOURCES)
	$(SHELLCHECK) $(SHELL_SOURCES)

check-cond-haskell: verify-source
	bash scripts/check-counterexample-haskell

check-edits:
	python3 scripts/build-example.py --check-edits

deps:
	$(BUILD_EXAMPLE) --deps-only

check-spec:
	$(BUILD_EXAMPLE) --check-spec

check-deadlock-local:
	rm -rf build/deadlock-local
	python3 scripts/check-deadlock-local.py --output build/deadlock-local

check-required: check-layout
	$(BUILD_EXAMPLE) --check

test-checks:
	python3 -m unittest discover -s scripts -p 'test_*.py'
	bash scripts/test-checks.sh

verify-source:
	python3 scripts/verify-source.py

# Generated rules only clean the current inventory. rocq dep can also see
# old .vo and .vos files for modules that moved between the two library roots.
.PHONY: clean-tests clean-theories clean-spec
clean-tests clean-theories clean-spec: clean-%:
	@if test -f $*/Makefile.coq; then $(MAKE) -C $* -f Makefile.coq clean; fi
	@find $* -type f \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' \
		-o -name '*.glob' -o -name '.*.aux' \) -delete
	@rm -f $*/Makefile.coq $*/Makefile.coq.conf $*/.Makefile.coq.d

clean: clean-tests clean-theories clean-spec
	rm -rf lib build __pycache__ tests/__pycache__ scripts/__pycache__
