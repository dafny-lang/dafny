// NONUNIFORM: checks the files that run writes for --build, not what the program does
// --boogie leaves the options of the command, here run's --build, as they are.
// RUN: rm -rf "%t.dir"
// RUN: %run --build "%t.dir/m" --boogie /vcsCores:1 "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t.dir/m.cs" "%s"
// CHECK: Main

method Main() {
}
