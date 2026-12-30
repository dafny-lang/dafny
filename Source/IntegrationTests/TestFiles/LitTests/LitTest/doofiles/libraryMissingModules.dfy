// RUN: %build -t:lib "%S/Inputs/missingModulesBase.dfy" --output "%S/Output/missingModulesBase.doo" > "%t"
// RUN: %build -t:lib "%S/Inputs/missingModules.dfy" --library "%S/Output/missingModulesBase.doo" --output "%S/Output/missingModules.doo" >> "%t"
// RUN: %exits-with 2 %resolve "%s" --library "%S/Output/missingModules.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The program does not use the modules of missingModules.doo, but resolution still reports the modules that they
// import, refine and replace, which are in missingModulesBase.doo, a library that the program is not given.

module Client {
}
