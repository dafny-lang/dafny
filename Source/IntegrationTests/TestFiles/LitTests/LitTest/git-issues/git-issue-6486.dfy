// Passing a.doo as a source file copies it into b.doo, so a program using both declares A twice.
// RUN: %build -t=lib "%S/Inputs/git-issue-6486-a.dfy" --output "%S/Output/git-issue-6486-a" > "%t"
// RUN: %build -t=lib "%S/Output/git-issue-6486-a.doo" "%S/Inputs/git-issue-6486-b.dfy" --output "%S/Output/git-issue-6486-b" >> "%t"
// RUN: %exits-with 2 %build -t=lib --show-snippets:true "%S/Output/git-issue-6486-a.doo" "%S/Output/git-issue-6486-b.doo" "%s" --output "%S/Output/git-issue-6486-c" >> "%t"
// With --library, b-lib.doo only refers to a.doo, so a program can use both:
// RUN: %build -t=lib --library "%S/Output/git-issue-6486-a.doo" "%S/Inputs/git-issue-6486-b.dfy" --output "%S/Output/git-issue-6486-b-lib" >> "%t"
// RUN: %build -t=lib --library "%S/Output/git-issue-6486-a.doo" --library "%S/Output/git-issue-6486-b-lib.doo" "%s" --output "%S/Output/git-issue-6486-c-lib" >> "%t"
// Building into the .doo itself leaves no second copy of it, so there is no note:
// RUN: %build -t=lib "%S/Output/git-issue-6486-a.doo" "%S/Inputs/git-issue-6486-b.dfy" --output "%S/Output/git-issue-6486-a" >> "%t"
// RUN: %diff "%s.expect" "%t"
module C {
  import A
  import B
}
