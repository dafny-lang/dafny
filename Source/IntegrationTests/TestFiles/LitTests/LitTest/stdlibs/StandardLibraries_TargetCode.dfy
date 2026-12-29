// RUN: %run --standard-libraries:true "%s" --input "%S/Inputs/StandardLibraries_TargetCode.cs" > "%t"
// RUN: %diff "%s.expect" "%t"

// The program's C# code calls Std.Base64, which its Dafny code does not use. Code in the target language
// can use any module of the libraries, so a program run with such code keeps them all.

module {:extern "Helper"} Helper {
  method {:extern "Helper.__default", "Go"} Go()
}

module App {
  import Std.Wrappers
  import Helper

  method Main() {
    var o: Wrappers.Option<int> := Wrappers.Some(1);
    print o, "\n";
    Helper.Go();
  }
}
