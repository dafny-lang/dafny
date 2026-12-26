// RUN: %exits-with 2 %baredafny generate-tests Block "%s"
// RUN: %exits-with 2 %baredafny find-dead-code "%s"

module M {
  method {:testEntry} m() {
    var x: int := true;
  }
}
