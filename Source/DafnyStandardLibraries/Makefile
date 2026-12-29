
# Invoking the CLI this way just to stay platform-independent. `dotnet run` would add a second per call.
DAFNY = dotnet --roll-forward LatestMajor ../../Binaries/Dafny.dll

NO_VERIFY := false # Use make update-binary NO_VERIFY=true to generate the binaries without verification
DOO_FILE_SOURCE=build/DafnyStandardLibraries.doo
DOO_FILE_TARGET=binaries/DafnyStandardLibraries.doo

# The library build leaves cores idle, so the documentation examples are checked next to it. The tests come after
# both, since next to the library build they would use nearly all of a macOS runner's 7 GB.
all:
	$(MAKE) check-binary check-examples
	$(MAKE) test
	$(MAKE) check-format

verify:
	$(DAFNY) verify src/Std/dfyconfig.toml
	$(MAKE) -C src/Std/TargetSpecific verify-all

# The library build is the longest step, so it gives the verifier all cores, not Dafny's default of half.
build-binary:
	$(DAFNY) build -t:lib --hidden-no-verify=$(NO_VERIFY) --cores 100% src/Std/dfyconfig.toml --output:${DOO_FILE_SOURCE}

check-binary: build-binary
	unzip -o ${DOO_FILE_SOURCE} -d build/current
	unzip -o ${DOO_FILE_TARGET} -d build/previous
	diff build/previous build/current
# Explicitly check for --hidden-no-verify since Dafny itself doesn't
	grep "hidden-no-verify = false" build/current/manifest.toml || \
		(echo "ERROR: doo file built with --hidden-no-verify, rebuild without this option" && exit 1)
	$(MAKE) -C src/Std/TargetSpecific check-binary-all

update-binary: build-binary
	cp ${DOO_FILE_SOURCE} ${DOO_FILE_TARGET}
	$(MAKE) -C src/Std/TargetSpecific update-binary-all
# Rebuild Dafny to pick up the new embedded assets
	dotnet build ../Dafny.slnx

# For now we only have examples and no dedicated tests.
# We will likely want a test directory as well,
# with deeper coverage of module functionality.

CS_TESTS = test-cs-examples test-cs-nondeterministic test-cs-target-specific
test-cs: $(CS_TESTS)

# The C# builds of `dafny test` start no compiler server or MSBuild nodes that outlive them.
$(CS_TESTS): export UseSharedCompilation = false
$(CS_TESTS): export MSBUILDDISABLENODEREUSE = 1

test-cs-examples:
	$(DAFNY) test $(VERIFY_OPTIONS) -t:cs examples/dfyconfig.toml examples/BoundedInts/NonDefault.cs --output:build/stdlibexamples --coverage-report:build/testcoverage

test-cs-nondeterministic:
	$(DAFNY) test $(VERIFY_OPTIONS) -t:cs examples/nondeterministic/dfyconfig.toml --output:build/stdlibexamples_nondeterministic --coverage-report:build/nondeterministic_testcoverage

test-cs-target-specific:
	TARGETLANG=cs $(MAKE) -C src/Std/TargetSpecific test

test-java:
	$(DAFNY) test $(VERIFY_OPTIONS) $(OTHER_TARGET_OPTIONS) -t:java examples/dfyconfig.toml examples/BoundedInts/Externs/NonDefault.java --output:build/stdlibexamples
# Iterators aren't supported on Java so we can't test the nondeterministic examples
	TARGETLANG=java $(MAKE) -C src/Std/TargetSpecific test

test-go:
	$(DAFNY) test $(VERIFY_OPTIONS) $(OTHER_TARGET_OPTIONS) -t:go examples/dfyconfig.toml examples/BoundedInts/NonDefault.go --output:build/stdlibexamples
	$(DAFNY) test $(VERIFY_OPTIONS) $(OTHER_TARGET_OPTIONS) -t:go examples/nondeterministic/dfyconfig.toml --output:build/stdlibexamples_nondeterministic
	TARGETLANG=go $(MAKE) -C src/Std/TargetSpecific test

test-py:
	$(DAFNY) test $(VERIFY_OPTIONS) $(OTHER_TARGET_OPTIONS) -t:py examples/dfyconfig.toml examples/BoundedInts/NonDefault.py --output:build/stdlibexamples
	$(DAFNY) test $(VERIFY_OPTIONS) $(OTHER_TARGET_OPTIONS) -t:py examples/nondeterministic/dfyconfig.toml --output:build/stdlibexamples_nondeterministic
	TARGETLANG=py $(MAKE) -C src/Std/TargetSpecific test

test-js:
	$(DAFNY) test $(VERIFY_OPTIONS) $(OTHER_TARGET_OPTIONS) -t:js examples/dfyconfig.toml examples/BoundedInts/NonDefault.js --output:build/stdlibexamples
	$(DAFNY) test $(VERIFY_OPTIONS) $(OTHER_TARGET_OPTIONS) -t:js examples/nondeterministic/dfyconfig.toml --output:build/stdlibexamples_nondeterministic
	TARGETLANG=js $(MAKE) -C src/Std/TargetSpecific test

# Importers of a replaceable module are verified against its specifications, not against the replacement that each
# target supplies in src/Std/TargetSpecific, and the examples import no replacement, so `make test` verifies them with
# C# only and compiles and runs them for the other targets.
test: OTHER_TARGET_OPTIONS = --no-verify
test: test-cs test-java test-go test-py test-js

# We only generate coverage from the C# tests
coverage: test-cs

format:
	$(DAFNY) format $(VERIFY_OPTIONS) .

check-format:
	$(DAFNY) format $(VERIFY_OPTIONS) . --check

# scripts/check-examples writes to the current directory, so each file is checked in a directory of its own.
DOC_CHECKS := $(patsubst ./%,check-examples/%,$(shell find . -name '*.md' -not -path './build/*'))
.PHONY: check-examples $(DOC_CHECKS)
check-examples: $(DOC_CHECKS)
$(DOC_CHECKS): check-examples/%:
	mkdir -p build/$@ && cd build/$@ && "$(CURDIR)/scripts/check-examples" "$(CURDIR)/$*"

clean:
	rm -rf build
