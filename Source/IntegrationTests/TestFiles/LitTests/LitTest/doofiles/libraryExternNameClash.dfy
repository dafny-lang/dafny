// RUN: %build -t:lib "%S/Inputs/externNameClashLibrary.dfy" --output "%S/Output/externNameClashLibrary.doo" > "%t"
// RUN: %build -t:lib "%S/Inputs/externNameClashLibraryB.dfy" --output "%S/Output/externNameClashLibraryB.doo" >> "%t"
// RUN: %exits-with 2 %resolve "%s" --library "%S/Output/externNameClashLibrary.doo" --library "%S/Output/externNameClashLibraryB.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The program does not use the libraries' modules, but resolution still reports that M's extern name is L's name,
// that K's extern name is N's name, and that A and B have the same extern name.

module {:extern "L"} M {
}

module N {
}
