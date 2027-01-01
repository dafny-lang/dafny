// NONUNIFORM: The extern name is the name of Std.Base64's compiled code in C#
// RUN: %run --target cs --standard-libraries:true --allow-external-contracts "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The extern name of IsBase64Char names the compiled code of Std.Base64, which the program does not import.
// The program keeps Std.Base64, so that its code is compiled with the program.

module App {
  predicate {:extern "Std.Base64.__default", "IsBase64Char"} IsBase64Char(c: char)

  method Main() {
    print IsBase64Char('A'), " ", IsBase64Char('$'), "\n";
  }
}
