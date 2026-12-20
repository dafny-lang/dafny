// RUN: %exits-with 4 %verify --standard-libraries:true "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

import ZDT = Std.ZonedDateTime

method ReadTwice() {
  var a := ZDT.NowZonedImpl();
  var b := ZDT.NowZonedImpl();
  assert |a| == 8 && |b| == 8;
  assert a == b;
}
