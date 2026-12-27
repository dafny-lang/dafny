// Building A keeps all of its MSBuild intermediates in obj/A, so programs built into one directory share no
// file in obj/. %rm fails on a missing path, and without -rf on a non-empty directory.
// RUN: %exits-with -any %rm -rf "%t"
// RUN: %build --target cs "%s" --output "%t/A"
// RUN: %rm -rf "%t/obj/A"
// RUN: %rm "%t/obj"

method Main() {
}
