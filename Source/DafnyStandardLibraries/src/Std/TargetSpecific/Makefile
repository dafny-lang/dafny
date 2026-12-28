
# This Makefile builds the individual DafnyStandardLibraries-<target>.doo
# binary files, containing libraries that are defined differently for
# different target languages.
# Currently this is only FileIO, but the source file naming pattern
# used here should work for others as well.
# DafnyStandardLibraries-notarget is used for non-compiled contexts
# such as `dafny verify`.

# Invoking the CLI this way just to stay platform-independent. `dotnet run` would add a second per call.
DAFNY = dotnet --roll-forward LatestMajor ../../../../../Binaries/Dafny.dll

NO_VERIFY := false
DOO_FILE_SOURCE=../../../build/DafnyStandardLibraries-${TARGETLANG}.doo
DOO_FILE_TARGET=../../../binaries/DafnyStandardLibraries-${TARGETLANG}.doo

verify: build-binary
verify-all: update-binary-all

build-binary:
	$(DAFNY) build -t:lib --hidden-no-verify=$(NO_VERIFY) dfyconfig.toml \
		`find . -name '*-${TARGETLANG}*.dfy' | sort` \
		--output:${DOO_FILE_SOURCE}

check-binary: build-binary
	unzip -o ${DOO_FILE_SOURCE} -d ../../../build/current-${TARGETLANG}
	unzip -o ${DOO_FILE_TARGET} -d ../../../build/rebuilt-${TARGETLANG}
	diff ../../../build/current-${TARGETLANG} ../../../build/rebuilt-${TARGETLANG}
# Explicitly check for --hidden-no-verify since Dafny itself doesn't
	grep "hidden-no-verify = false" ../../../build/current-${TARGETLANG}/manifest.toml || \
		(echo "ERROR: doo file built with --hidden-no-verify, rebuild without this option" && exit 1)


TARGETLANGS = notarget cs java js go py

check-binary-all: $(addprefix check-binary-,$(TARGETLANGS)) ;

check-binary-%:
	$(MAKE) check-binary TARGETLANG=$*

update-binary: build-binary
	cp ${DOO_FILE_SOURCE} ${DOO_FILE_TARGET}

update-binary-all: $(addprefix update-binary-,$(TARGETLANGS)) ;

update-binary-%:
	$(MAKE) update-binary TARGETLANG=$*

test:
	$(DAFNY) test -t:${TARGETLANG} ../../../examples/TargetSpecific/dfyconfig.toml --output:../../../build/stdlibexamples_targetspecific \
		`find ../../../examples/TargetSpecific -name '*-${TARGETLANG}*.dfy' | sort`

test-all:
	$(MAKE) test TARGETLANG=cs
	$(MAKE) test TARGETLANG=java
	$(MAKE) test TARGETLANG=js
	$(MAKE) test TARGETLANG=go
	$(MAKE) test TARGETLANG=py
