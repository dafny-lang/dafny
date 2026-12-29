// RUN: %build -t:lib "%S/Inputs/duplicateModuleA.dfy" --output "%S/Output/duplicateModuleA.doo" > "%t"
// RUN: %build -t:lib "%S/Inputs/duplicateModuleB.dfy" --output "%S/Output/duplicateModuleB.doo" >> "%t"
// RUN: %exits-with 2 %resolve "%s" --library "%S/Output/duplicateModuleA.doo" --library "%S/Output/duplicateModuleB.doo" >> "%t"
// RUN: %build -t:lib "%S/Inputs/duplicateModuleC.dfy" --output "%S/Output/duplicateModuleC.doo" >> "%t"
// RUN: %exits-with 2 %resolve "%s" --library "%S/Output/duplicateModuleA.doo" --library "%S/Output/duplicateModuleC.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The program does not use Util.Helpers, but resolution still reports that two libraries declare it, and that
// another library declares a constant Util.Helpers.

module Client {
}
