// RUN: %resolve --print-includes Immediate "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%S/printIncludes.dfy.immediate.check"
// RUN: %resolve --print-includes Transitive "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%S/printIncludes.dfy.transitive.check"
// Like resolve, --print-includes does not verify libraries, so they get no warning.
// RUN: %resolve --print-includes Immediate --library "%S/Inputs/printIncludesB.dfy" "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%S/printIncludes.dfy.immediate.check"

include "Inputs/printIncludesA.dfy"

// Only resolution, which --print-includes skips, reports this error.
const x: int := true
