// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

lemma MinusThenPlus(o: ORDINAL, m: nat, n: nat)
  requires m <= o.Offset
  ensures (o - (m as ORDINAL)) + (n as ORDINAL) ==
    if n <= m then o - ((m - n) as ORDINAL) else o + ((n - m) as ORDINAL)
{
}

lemma False()
  ensures false // error
{
  assert (exists p: ORDINAL :: p < 0) ==> ((0 as ORDINAL) - 1) + 1 == 0;
}
