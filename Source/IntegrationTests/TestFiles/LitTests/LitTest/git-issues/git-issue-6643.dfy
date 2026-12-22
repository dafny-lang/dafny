// RUN: %exits-with 4 %verify --standard-libraries:true "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method ReadTwice() {
  var a := Std.ZonedDateTime.NowZonedImpl();
  var b := Std.ZonedDateTime.NowZonedImpl();
  assert a == b;
}
