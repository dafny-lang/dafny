// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

codatatype Stream = Cons(head: int, tail: Stream)
datatype Box = Box(s: Stream)

ghost function {:abstemious} PrefixEquality(s: Stream, t: Stream, k: nat): Stream {
  if s ==#[2] t then Cons(0, s) else if s !=#[k] t then Cons(1, s) else Cons(2, s) // error (x2)
}

ghost function {:abstemious} Collections(s: Stream, t: Stream): Stream {
  if [s] == [t] then // error
    Cons(0, s)
  else if s in {t} then // error
    Cons(1, s)
  else if |{s, t}| == 1 then // error
    Cons(2, s)
  else if multiset{s}[t] == 1 then // error
    Cons(3, s)
  else if map[t := 0][s := 1][t] == 1 then // error
    Cons(4, s)
  else
    Cons(5, s)
}

ghost function {:abstemious} InDatatype(s: Stream, t: Stream): Stream {
  if Box(s) == Box(t) then Cons(0, s) else Cons(1, s) // error
}

ghost function {:abstemious} NoComparison(s: Stream, t: Stream, i: nat, m: map<int, Stream>): Stream
  requires i < 2 && i in m
{
  Cons(i, ([s] + [t])[i])
}
