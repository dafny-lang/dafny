// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %run --no-verify --target cs "%s" >> "%t"
// RUN: %run --no-verify --target py "%s" >> "%t"
// RUN: %audit "%S/Inputs/git-issue-6871-assumptions.dfy" >> "%t"
// RUN: %exits-with 3 %run --allow-warnings --target cs "%S/Inputs/git-issue-6871-assumptions.dfy" >> "%t"
// RUN: %exits-with 3 %run --allow-warnings --target py "%S/Inputs/git-issue-6871-assumptions.dfy" >> "%t"
// RUN: %audit "%S/Inputs/git-issue-6871-include.dfy" >> "%t"
// RUN: %exits-with 3 %run --allow-warnings --target cs --test-assumptions Externs --allow-external-contracts "%S/Inputs/git-issue-6871-extern.dfy" --input "%S/Inputs/git-issue-6871-extern-impl.cs" >> "%t"
// RUN: %diff "%s.expect" "%t"

// Several passes did not look inside the body of an iterator. A match statement there, or a forall
// statement with an ensures clause, crashed Dafny.

datatype Tree = Leaf | Node(left: Tree, value: int, right: Tree)

datatype Outcome = Success(value: int) | Failure(error: string)

function Half(n: int): Outcome {
  if n % 2 == 0 then Success(n / 2) else Failure("odd")
}

lemma Positive(t: Tree)
  ensures Size(t) >= 0
{
}

function Size(t: Tree): int {
  match t case Leaf => 0 case Node(l, _, r) => Size(l) + 1 + Size(r)
}

// Match statements and expressions, nested in each other and in other statements

iterator Matches(t: Tree, n: nat) yields (x: int, s: string)
  requires match t case Leaf => n == 0 case Node(_, _, _) => true
  yield ensures match s case "leaf" => x == 0 case _ => true
{
  match t {
    case Leaf =>
      x, s := 0, "leaf";
      yield;
      assert t.Leaf?;
    case Node(Node(_, a, _), b, Leaf) =>
      x, s := a + b, "left";
      yield;
      assert t.left.Node?;
    case Node(_, v, _) =>
      x := match t.left case Node(_, w, _) => w case Leaf => match t.right { case Leaf => v case Node(_, w, _) => v + w };
      s := "other";
      yield;
      assert v == t.value;
  }
  var i := 0;
  while i < n
    invariant match t case Leaf => n == 0 case Node(_, _, _) => i <= n
  {
    if match t { case Leaf => false case Node(_, v, _) => v == i } {
      match Half(i) {
        case Success(h) => x, s := h, "even"; yield;
        case Failure(e) => x, s := i, e; yield;
      }
    }
    i := i + 1;
  }
  forall u: Tree | u.Node?
    ensures match u case Node(l, _, _) => Size(u) > Size(l) case Leaf => false
  {
    match u {
      case Node(l, _, r) => Positive(l); Positive(r);
    }
  }
  assert Size(t) >= 0 by {
    match t {
      case Leaf =>
      case Node(l, _, r) => Positive(l); Positive(r);
    }
  }
  var y;
  opaque
    ensures y >= 0
  {
    match t {
      case Leaf => y := 0;
      case Node(_, v, _) => y := if v < 0 then -v else v;
    }
  }
  var f := (u: Tree) => match u case Leaf => 0 case Node(_, v, _) => v;
  x, s := y + f(t), "end";
  yield;
}

iterator ForallStatement(a: array<int>) yields (z: int) {
  forall i | 0 <= i < a.Length ensures a[i] == a[i] { }
  yield;
}

// Negative controls: what a match establishes is checked, and no more is known

iterator WrongMatch(t: Tree) yields (x: int)
  yield ensures match t case Leaf => x == 0 case Node(_, v, _) => x == v
{
  match t {
    case Leaf =>
      assert t.Node?; // error
      x := 0;
      yield;
    case Node(_, v, _) =>
      x := v + 1;
      yield; // error: yield ensures
  }
}

iterator WrongMatchExpression(t: Tree) yields (x: int) {
  x := match t case Node(_, v, _) => v; // error: missing case
  yield;
}

// Vacuity: the ends of the bodies above can be reached

iterator Reachable(t: Tree, n: nat) yields (x: int) {
  match t {
    case Leaf => x := n; yield;
    case Node(_, v, _) => x := v; yield;
  }
  assert false; // error
}

method Main() decreases * {
  var t := Node(Node(Leaf, 3, Leaf), 2, Leaf);
  var i := new Matches(t, 4);
  var more := true;
  while more
    invariant (more ==> i.Valid()) && fresh(i._new)
    decreases *
  {
    more := i.MoveNext();
    if more { print i.x, " ", i.s, "\n"; }
  }
}
