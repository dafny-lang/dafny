// RUN: %verify --bprint "%t.bpl" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %OutputCheck --file-to-check "%t.bpl" "%s"

// The loop through a[i] and a[i + 1] needs a trigger with i + 1, which no trigger may contain, so the verifier binds a
// variable to it, defined by it, and the trigger and the body have the variable where they have i + 1
// CHECK: \(forall i#[0-9]+: int, _t#[0-9]+: int ::
// CHECK-NEXT: \{ read\(\$Heap, a#0, IndexField\(_t#[0-9]+\)\), read\(\$Heap, a#0, IndexField\(i#[0-9]+\)\) \}
// CHECK-NEXT: _t#[0-9]+ == i#[0-9]+ \+ 1
// CHECK: <= \$Unbox\(read\(\$Heap, a#0, IndexField\(_t#[0-9]+\)\)\): int\);
lemma Sorted(a: array<int>, n: int)
  requires forall i :: 0 <= i < a.Length - 1 ==> a[i] <= a[i + 1]
  requires 0 <= n < a.Length - 1
  ensures a[n] <= a[n + 1]
{
}

function F(x: int): int

// The existence check of a :| takes no triggers for the named x + 1, which need both F(x) and F(x + 1), so the
// solver's own pattern finds the witness 5 from F(5)
method SuchThat()
  requires forall y :: y > 3 ==> F(y) <= F(y + 1)
  requires F(5) == 0
{
  var x :| F(x) <= F(x + 1);
}

// A named term can have binders, which the verifier compares up to the names of their variables, as each translation
// of a set comprehension names its lambda's variable anew
method Let(k: int)
  requires forall x :: F(x) <= F(x + (var z := k; z))
{
  assert F(3) <= F(3 + (var z := k; z));
}

method SetComprehension(S: set<int>)
  requires forall x :: F(x) <= F(x + |set j | j in S && j > 0|)
{
  assert F(3) <= F(3 + |set j | j in S && j > 0|);
}

// The trigger has the formal k only in the named term, which the translation binds, so the verifier inlines P also
// for an argument that no trigger may contain
ghost predicate P(k: int, n: nat) {
  if n == 0 then forall i :: F(i) <= F(i + k) else P(k, n - 1)
}

method Inlined(c: int)
  requires forall i :: F(i) <= F(i + (c + 1))
{
  assert P(c + 1, 1);
}

function Half(x: int): int
  requires 0 <= x
{
  x / 2
}

lemma {:axiom} L(x: int)
  requires 0 <= x
  ensures F(x) <= F(x + Half(x))

// Half's CanCall, which evaluating the named i + Half(i) needs, does not depend on the variable's definition
lemma Evaluated()
  requires forall i :: 0 <= i ==> F(i) <= F(i + Half(i))
  ensures F(4) <= F(6)
{
}

// Nor in the fact that a forall statement exports, which binds the variable too
// CHECK: assume \(forall x#[0-9_]+: int, _t#[0-9_]+: int ::
// CHECK: ==> _module.__default.F\(x#[0-9_]+\) <= _module.__default.F\(_t#[0-9_]+\)\)\);
method EvaluatedAfterForallStatement() {
  forall x | 0 <= x < 10 {
    L(x);
  }
  assert F(4) <= F(6);
}

// The induction hypothesis binds the variable too
// CHECK: \(forall n\$ih#[0-9]+#[0-9]+: int, _t#[0-9]+: int ::
lemma Induction()
  ensures forall n: nat {:induction n} :: F(n) <= F(n + 1)
{
  assume {:axiom} false;
}
