// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

lemma NonNegative(n: nat)
  ensures n >= 0
{
}

lemma NonNegativeSeq(s: seq<nat>)
  ensures forall i :: 0 <= i < |s| ==> s[i] >= 0
{
}

lemma FalseJoinBottom()
  ensures false
{
  var n: nat := 0;
  var x :| x == -1;
  NonNegative(if false then n else x);
}

lemma FalseSelfCycle()
  ensures false
{
  var n: nat := 0;
  var x :| x == -1;
  if * {
    x := x;
  }
  NonNegative(if false then n else x);
}

lemma FalseNestedBottom()
  ensures false
{
  var n: nat := 1;
  var s :| s == [-1];
  NonNegativeSeq(if false then [n] else s);
}

method FalseJoinFixpoint()
  ensures false
{
  var n: nat := 1;
  var s1, s2, s3 := [n], [n], [n];
  for i := 0 to 4
    invariant |s1| == |s2| == |s3| == 1
    invariant i >= 1 ==> s1 == [-1]
    invariant i >= 2 ==> s2 == [-1]
    invariant i >= 3 ==> s3 == [-1]
    invariant i < 4
  {
    var y := s3[0];
    NonNegative(y);
    s3 := s2;
    s2 := s1;
    s1 := [-1];
  }
}

method FalseJoinAlias()
{
  var S: set<seq<int>> := {[-1]};
  var t: seq<nat> := [3];
  assert forall x | x in S :: (if |x| == 1 then x else t) == x ==> (|x| == 1 ==> x[0] >= 0);
}

lemma ValidRefinements()
{
  var n: nat := 0;
  var x := n;
  NonNegative(if false then n else x);
  var s := [n];
  NonNegative(s[0]);
  var s2 := s;
  s2 := [n];
  NonNegative(s2[0]);
}
