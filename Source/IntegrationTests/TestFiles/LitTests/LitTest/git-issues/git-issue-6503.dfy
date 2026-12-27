// RUN: %testDafnyForEachResolver "%s"

datatype OnOff = On | Off

lemma Test<K(0)>(t: OnOff) {
  match t
  case On =>
  case Off =>
    var x: K :| true;
}
