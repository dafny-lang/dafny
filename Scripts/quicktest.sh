#! /bin/bash

echo "method m() { assert 1+1 == 2; }" > a.dfy
echo "method m() { assert 1+1 == 3; }" > b.dfy
echo 'method Main() { print (42,131), "\n"; }' > c.dfy

tmp=quicktest.tmp
tmpx=quicktest.tmpx

# On Windows, Dafny and compiled Python programs end lines with CRLF.
same() { tr -d '\r' | diff - "$1"; }

# Dafny's Python backend runs python3, except on Windows.
if [ "$OS" = Windows_NT ]; then PYTHON=python; else PYTHON=python3; fi

DIR="$(dirname ${BASH_SOURCE[0]})"
if [ -n "$1" ]; then
  DAFNY=$1
else
  DAFNY=$DIR/dafny
fi

echo "" > $tmp
echo "Dafny program verifier finished with 1 verified, 0 errors" >> $tmp

echo Should succeed
$DAFNY verify a.dfy | same $tmp || exit 1

echo "Dafny program verifier finished with 0 verified, 1 error" > $tmp

echo Should fail
$DAFNY verify b.dfy | tail -1 | same $tmp || exit 1

echo "" > $tmp
echo "Dafny program verifier finished with 0 verified, 0 errors" >> $tmp
echo "(42, 131)" >> $tmp

echo Running with C#
$DAFNY run -t:cs c.dfy | same $tmp || exit 1
echo Running with Javascript
$DAFNY run -t:js c.dfy | same $tmp || exit 1
echo Running with Java
$DAFNY run -t:java c.dfy | same $tmp || exit 1
echo Running with Go
$DAFNY run -t:go c.dfy | same $tmp || exit 1
echo Running with Python
$DAFNY run -t:py c.dfy | same $tmp || exit 1
echo Running with Rust
$DAFNY run -t:rs --enforce-determinism c.dfy | same $tmp || exit 1

rm -rf c-go c-java c-py c.jar c c.dll c.exe c.js c.runtimeconfig.json
echo "" > $tmp
echo "Dafny program verifier finished with 0 verified, 0 errors" >> $tmp
echo "(42, 131)" > $tmpx

echo Building with C#
$DAFNY build -t:cs c.dfy | same $tmp || exit 1
dotnet c.dll | same $tmpx || exit 1
echo Building with Javascript
$DAFNY build -t:js c.dfy | same $tmp || exit 1
node c.js | same $tmpx || exit 1
echo Building with Java
$DAFNY build -t:java c.dfy | same $tmp || exit 1
java -jar c.jar | same $tmpx || exit 1
echo Building with Go
$DAFNY build -t:go c.dfy | same $tmp || exit 1
./c | same $tmpx || exit 1
(cd c-go; GO111MODULE=auto GOPATH=`pwd` go run src/c.go) | same $tmpx || exit 1
echo Building with Python
$DAFNY build -t:py c.dfy | same $tmp || exit 1
$PYTHON c-py/__main__.py | same $tmpx || exit 1
echo Building with Rust
$DAFNY build -t:rs --enforce-determinism c.dfy | same $tmp || exit 1
./c-rust/target/debug/c | same $tmpx || exit 1

echo Quicktest script succeeded

rm -rf a.dfy b.dfy c.dfy c-go c-java c-py c.jar c c.dll c.exe c.js c-rust c.runtimeconfig.json
rm $tmp $tmpx
