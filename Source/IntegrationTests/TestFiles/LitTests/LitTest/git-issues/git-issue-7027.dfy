// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The issue's example: the block tells nothing about whether x was definitely assigned before it.
method Local() {
  ghost var x: int;
  if !assigned(x) {
    opaque ensures x == 5 {
      x := 5;
    }
    assert false; // error
  }
}

type Big = x: int | 5 < x witness *

class C {
  ghost var f: Big

  // The same for a field before new;.
  constructor Field() {
    if !assigned(f) {
      opaque ensures assigned(f) {
        f := 6;
      }
      assert false; // error
    }
  }

  // A field that is definitely assigned before a loop stays so, also if an opaque block in the loop assigns it.
  constructor StaysAssigned(b: bool) {
    if b {
      f := 6;
    }
    if !b {
      f := 7;
    }
    for i := 0 to 10 {
      opaque {
        f := 8;
      }
    }
  }

  // The same where the loop assigns f directly.
  constructor StaysAssignedWithoutBlock(b: bool) {
    if b {
      f := 6;
    }
    if !b {
      f := 7;
    }
    for i := 0 to 10 {
      f := 8;
    }
  }
}
