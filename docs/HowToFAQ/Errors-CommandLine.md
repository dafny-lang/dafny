
<!-- %default %useHeadings %check-ids -->

<!-- DafnyDriver/DafnyDriver.cs -->

## **Error: No compiler found for target _target_; expecting one of _known_** {#cli_unknown_compiler}

<!-- %check-cli %err -->
```bash
dafny build -t:zzz
```

The `-t` or `--target` options specifies which backend compiler to use for 
those dafny commands that compile dafny to other programming languages. 
This error message says that the named language is not supported.

## **Error: no Dafny source files were specified as input** {#cli_no_files}

<!-- %check-cli -->
```bash
dafny resolve
```

Any valid dafny invocation requires at least one .dfy file. 
The only exceptions are the special commands like `--help` and `--version`.


## **Error: malformed doo file _file_** {#cli_bad_doo}

<!-- %no-check --> <!-- TODO - not working on CI because of extra file -->
```bash
dafny resolve --use-basename-for-filename testsource/test1.dfy testsource/BadDoo.doo
```

This error message says that the `.doo` file could not be unzipped or that its manifest could not be read.
It indicates that the file is either corrupted or misnamed (it should not be a .doo file).

## **Error: file _name_ not found** {#cli_file_not_found}

<!-- %check-cli -->
```bash
dafny build -t:java testfiles/a.dfy zzz.java
```

This error message simply states that the named file could not be found
by the dafny tool. Note that files on the command-line are named
relative to the current working directory of the shell in which the
command is invoked or are absolute file paths. In particular, this
instance of this error message identifies non-.dfy files that still
have permitted extensions (according to the target platform) but
cannot be found in the file system.
    
## **Error: command-line argument '--zzz' is neither a recognized option nor a Dafny input file (.dfy, .doo, or .toml).** {#cli_bad_option}

<!-- %check-cli -->
```bash
dafny resolve --zzz
```

The named command-line argument is either a misspelled option or a filename
in an unrecognized form (e.g., with no filename extension).
An invalid option with a filename as value can look like either one, such as `--out:a.doo`.

## **Error: The legacy command-line interface was removed. The equivalent command is:** {#cli_legacy_command_line}

<!-- %check-cli %first -->
```bash
dafny /compile:0 testfiles/a.dfy
```

Dafny no longer runs a command line written for the legacy CLI, which has no command, such as `verify`, and uses
options that begin with `-` or `/`. Instead, it prints the equivalent command, with the options that keep the
legacy defaults and a note for each option that has no equivalent. `dafny /help` lists the replacement of each
legacy option.

## **Error: '_name_': Filename extension '_ext_' is not supported. Input files must be Dafny programs (.dfy) or supported auxiliary files (_ext_)** {#cli_bad_extension}

<!-- %check-cli -->
```bash
dafny build z.zzz
```

Dafny programs are in files with a `.dfy` extension.
A Dafny program may be combined with other files appropriate to the
target programming language being used, such as `.dll` files for C#
or `.java` or `.jar` files for Java. The stated extension is not
recognized.

<!--
## **Error: The command-line contains no .dfy files** {#cli-no-dafny-file_2}

 TODO - this appears to be no longer reachable -->

<!--
## **Error: The command-line contains no .dfy files** {#cli-no-dafny-folder}

 TODO - this appears to be no longer reachable -->

## **Error: Only one .dfy file can be specified for testing** {#cli-test-generation}

<!-- %no-check -->
```bash
dafny generate-tests block x.dfy y.dfy
```

The test-generation tool is still experimental.
However, it is expected to take just a single `.dfy` file as input.


## **Error: Feature not supported for this compilation target: _feature_** {#f_unsupported_feature}

<!-- %check-run %exit 3 %options -t:cpp --unicode-char=true -->
```dafny
method m() {}
```

The backends that Dafny supports have their own limitations on the ability to implement some of Dafny's features. 
This error message indicates that the Dafny program in question has hit one of these limitations. 
Some limitations are inherent in the language, but others are a question of implementation priorities to date.
If the feature is an important one for your project, communicate with the Dafny team to determine if the 
omission can be corrected.

## **Please use the '--check' and/or '--print' option as stdin cannot be formatted in place.** {#f_missing_format_option}

<!-- %check-cli %err %first -->
```bash
dafny format --stdin
```

The dafny `format` command formats its input dafny program. The default behavior is to format the input files
in place. It can instead just check that the file is formatted (`--check`) or print the formatted version to 
stdout (`--print`). If the `--stdin` option is used, the input dafny program is taken from stdin, in which case
it cannot be formatted in place, so either the `--check` or `--print` options must be used in conjunction with `--stdin`.

## **The file _file_ needs to be formatted** {#f_file_needs_formatting}

<!-- %check-cli -->
dafny format testsource/test2.dfy
-->

This message is not an error. Rather it is the expected output of the `dafny format` command when
`--check` is used: it states that the named input file is not formatted according to Dafny style.
You can use `--print` to see the output. Also for an input file `test.dfy`, the command
`dafny format --print test.dfy | diff test.dfy -` provides a diff between the original and the formatted files
(without making any changes).

<!-- DafnyDriver/VerificationResultLogger.cs -->

## **Error: unsupported verification logger config: _config_** {#cli_verification_logger}

<!-- %verify %err %first -->
```bash 
--log-format:z
```

The `--log-format` option has these alternatives: trx, csv, json, text.

## **Argument '_argument_' not recognized. _Alternatives_** {#cli_quantifier_syntax}

<!-- %no-check TODO: Outputs the help document  -->
```bash 
dafny resolve --show-snippets:false --quantifier-syntax:2 null.dfy
```

This is a generic error message about command-line arguments,
indicating that the value given (after the `:` or `=` or as the next command-line argument) is not recognized as a valid value for the given option.

The correct spellings of the valid values should be stated 
in the help document (`dafny <command> -h`).


<!-- In boogie option processing -->

## **Error: unknown switch: _switch_** {#cli_unknown_legacy_option}

<!-- %check-cli %err %first -->
```bash
dafny verify --boogie /zzz testfiles/a.dfy
```

This error results from passing an unknown Boogie option with `--boogie`. `dafny verify --boogie-help` lists
Boogie's options.

## **Error: _option_ is an option of Dafny's legacy command line, not of Boogie; _replacement_** {#cli_legacy_option_in_boogie}

<!-- %check-cli %err %first -->
```bash
dafny verify --boogie /compile:0 testfiles/a.dfy
```

The `--boogie` option takes Boogie's options only, not those of Dafny's legacy command line, which was removed.
The message says what replaces the option, if anything, as `dafny /help` does.
