// RUN: ! %verify --standard-libraries=true %s &> "%t"
// RUN: %diff "%s.expect" "%t"

method Foo() returns (x: int)
  ensures x > 4 
{
  x := 1;
  var y := 1;
  opaque
    ensures x > 3 
  {
    x := x + y;
    x := x + 2;
  }
  assert x == 4; // error
  x := x + y;
}

method StructuredCommandsIf(t: bool)
{
  var x := 1;
  opaque 
  {
    if (t) {
      x := x + 2;
    } 
  }
  assert x >= 1; // error
}

method StructuredCommandsWhile()
{
  var x := 1;
  opaque 
  {
    while (x > 0)
      decreases x 
    {
      x := x - 1;
    } 
  }
  assert x >= 1; // error
}

method BadlyFormedSpec()
{
  var x := 1;
  opaque 
    ensures 3 / x == 1 // error: possible division by zero
  {
    x := 3;
  }
  var y;
  opaque ensures y == y { } // error: y is not assigned
  y := 1;
}

class Wrapper {
 var x: int
}

method ContainingMethodModifies(wrapper: Wrapper, unchangedWrapper: Wrapper) returns (x: int)
  modifies wrapper
  ensures x > 4 
{
  wrapper.x := 2;
  opaque
    ensures wrapper.x > 3 
  {
    wrapper.x := wrapper.x + 2;
    unchangedWrapper.x := 10; // error
  }
  x := wrapper.x + 1;
}

method ExplicitModifies(wrapper: Wrapper) returns (x: int)
  modifies wrapper
  ensures x > 4 
{
  wrapper.x := 2;
  opaque
    ensures wrapper.x > 3 
    modifies {}
  {
    wrapper.x := wrapper.x + 2; // error
  }
  x := wrapper.x + 1;
}

method ModifiesTooMuch(wrapper: Wrapper, unchangedWrapper: Wrapper)
  modifies wrapper
{
  opaque
    modifies wrapper, unchangedWrapper // error
  {
    unchangedWrapper.x := 10;
  }
}

method Nested(w1: Wrapper, w2: Wrapper)
  modifies w1, w2
{
  opaque
    modifies w1 
  {
    opaque modifies w2 // error 
    {
      w2.x := 10;
    }
  }
}

method DefiniteAssignment()
{
  var x: int; 
  opaque
    ensures x == 3
  {
    x := 3;
  } 
  var target := x;
  var y: int;
  opaque
  {
    y := 4;
  }
  target := y; // error: !assigned(y) 
  var z: int;
  opaque 
    ensures z == z // error !assigned(z)
  {
    if (*) {
      z := 5;
    }
  }
  target := z;
}

method EnsuresDoesNotHold() {
  var x: int;
  opaque 
    ensures false
  {
    x := 3;
  }
}

import opened Std.Wrappers
method Returns(input: Option<int>) returns (r: Option<int>)
  requires input.Some? ==> input == Some(3)
{
  var x: int; 
  opaque
    ensures x == 3
  {
    x :- input;
  } 
  var y: int;
  opaque
  {
    y := 4;
    return Some(y);
  }
  var z: int;
  opaque
    ensures z > 5
  {
    z :| z > 10;
  }
  r := Some(z);
}

method MultipleAssignment() returns (r: int) {
  var tuple := (3,2);
  var x: int;
  var y: int;  
  opaque
    ensures x == 3
  {
    x, y := tuple.0, tuple.1;
  }
  r := x;
}

method FlattenedMatch(x: Option<int>, y: Option<int>) {
   // This match statement must copy some of the case bodies when flattening
   var z := 3;
   opaque {
     match (x, y) {
       case (Some(a), _) =>
         var y := a;
       case (_, Some(b)) =>
         var z := b;
       case _ =>
     }
   }
   assert z == 3;
}

method ModifiesFresh(w: Wrapper)
{
  opaque modifies {} 
  {
    var wrapper := new Wrapper;
    wrapper.x := 2;
    w.x := 3;
  }
}

method ImplicitModifiesClause(w: Wrapper)
  modifies w
{
  w.x := 2;
  opaque
  {
    w.x := 3;
  }
  assert w.x == 2;
}

method FreshEnsures() {
  var c: object;
  opaque
    ensures fresh(c) // !old(allocated(c)) && allocated(c)
  {
    c := new object;
  }
  assert false;
}

class GranularModifies
{
  var x : int
  var y : int
  var objects: set<GranularModifies>

  method foo()
    modifies this
    ensures x == 1
    ensures y == 1
  {
    x := 1;
    objects := {this};
    opaque
      modifies objects`y
      ensures y == 1
      // ensures x == 1
    {
      y := 1;
    }
  }
}

method EmptyBody(w: Wrapper)
  modifies w
{
  w.x := 2;
  opaque
    modifies w
  {
  }
  assert w.x == 2; // error
}

method EmptyBodyInGhostIfInLoop(w: Wrapper, ghost g: bool, n: nat)
  modifies w
{
  var x := w.x;
  for i := 0 to n {
    if g {
      opaque
        modifies w
      {
      }
      assert w.x == x;
    }
  }
  assert w.x == x;
}

// MatchFlattener resolves the flattened match again, as ghost since its cases are
method EmptyBodyInMatch(w: Wrapper, o: Option<int>)
  modifies w
{
  w.x := 2;
  match o {
    case Some(_) =>
      opaque
        modifies w
      {
      }
    case None =>
  }
  assert w.x == 2; // error
}

method EmptyBodyInLoop(w: Wrapper, n: nat)
  modifies w
{
  w.x := 2;
  for i := 0 to n {
    opaque
      modifies w
    {
    }
  }
  assert w.x == 2; // error
}

method EmptyBodyInLoopWithoutModifies(w: Wrapper, n: nat)
  modifies w
{
  w.x := 2;
  for i := 0 to n {
    opaque {
    }
  }
  assert w.x == 2; // error
}

class Counter {
  var x: int
  ghost var count: int
}

method EmptyBodyInLoopWithGhostFrame(c: Counter, n: nat)
  modifies c
{
  c.x := 2;
  for i := 0 to n {
    opaque
      modifies {}
    {
    }
    opaque
      modifies c`count
    {
    }
  }
  assert c.x == 2;
}

type Empty = x: int | false witness *

predicate Small(e: Empty) {
  e < 10
}

// An ensures clause that quantifies over an empty type holds trivially and tells the code after the block nothing.
method QuantifierOverEmptyType() {
  opaque
    ensures forall e: Empty :: Small(e)
  {
  }
  assert false; // error
}

// An opaque block may change what a loop without a body in it may change.
method NestedLoopWithoutBody() {
  var c := 0;
  opaque
    ensures c == 1
  {
    while c != 1
      invariant true
  }
  assert false; // error
}
