// RUN: %build -t:lib "%S/Inputs/replaceableModule.dfy" --output "%S/Output/replaceableModule.doo" > "%t"
// RUN: %build -t:lib "%S/Inputs/replacingModuleA.dfy" --library "%S/Output/replaceableModule.doo" --output "%S/Output/replacingModuleA.doo" >> "%t"
// RUN: %build -t:lib "%S/Inputs/replacingModuleB.dfy" --library "%S/Output/replaceableModule.doo" --output "%S/Output/replacingModuleB.doo" >> "%t"
// RUN: %exits-with 2 %resolve "%s" --library "%S/Output/replaceableModule.doo" --library "%S/Output/replacingModuleA.doo" --library "%S/Output/replacingModuleB.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The program does not use R, R1 or R2, but resolution still reports that R1 and R2 both replace R.

module Client {
}
