// RUN: %exits-with 4 %build --boogie /tracePOs "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

include "git-issue59.dfyi"

method foo(x:byte) {
  var y:byte := x+1;
   }

