// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// This file gives some regression tests, where Dafny once had crashed when an imported module
// or nested module was not successfully resolved.

module ImportTests {
  module LibraryModule {
    datatype Packet = Packet(UndeclaredType)  // error: UndeclaredType
  }

  module MainModule {
    import LibraryModule
    method M() {
      var x: set<LibraryModule.Packet>;  // this once caused crash
    }
  }
}

module NestedTests {
  module OuterModule {
    module NestedModule {
      datatype Packet = Packet(UndeclaredType)  // error: UndeclaredType
    }

    method M() {
      var x: set<NestedModule.Packet>;  // this once caused crash
    }
  }
}

module FacadeTests {
  module Template {
    datatype Packet = Packet(UndeclaredType)  // error: UndeclaredType
  }

  abstract module ClientModule {
    import T : Template
    method M() {
      var x: set<T.Packet>;  // this once caused crash
    }
  }
}

module GoodDoublyNestedModule {
  module Middle {
    module Inner {
      class GoodType { }
    }
  }
  import MI = Middle.Inner
}

module BadImportNames {
  module Middle {
    module Inner {
    }
  }
  import MI = Middle.I  // error: there's no module called Middle.I
}

// --------------------------------------------------------------------------------

module ModuleWithErrors {
  datatype Packet = Packet(UndeclaredType)  // error: UndeclaredType
}

module ClientOfErroneousModule0 {
  import ModuleWithErrors // error: not resolving this module, because of error in imported module
  method M() {
    var u: int := true; // no error is reported here
  }
}

module ClientOfErroneousModule1 {
  import ModuleWithErrors // no additional error reported here, because this module proper is empty
}

module ClientOfErroneousModule2 {
  import ModuleWithErrors // error: not resolving this module, because of error in imported module
  class C {
    method M() {
      var u: int := true; // no error is reported here
    }
  }
}

module ClientOfErroneousModule2' {
  import ModuleWithErrors // no additional error reported here, because this module proper is empty
  trait T { }
  class C { }
}

module ClientOfErroneousModule2'' {
  import ModuleWithErrors // error: not resolving this module, because of error in imported module
  trait T { }
  class C extends T { }
}

module ClientOfErroneousModule2'3 {
  import ModuleWithErrors // error: not resolving this module, because of error in imported module
  class C extends TraitThatDoesNotExist { }
}

module ClientOfErroneousModule3 {
  import ModuleWithErrors // error: not resolving this module, because of error in imported module
  datatype Color = Artic | Mint | Lilac
  {
    method M() {
      var u: int := true; // no error is reported here
    }
  }
}

module ClientOfErroneousModule3' {
  import ModuleWithErrors // no additional error reported here, because this module proper is empty
  datatype Color = Artic | Mint | Lilac
}

module ClientOfErroneousModule3'' {
  import ModuleWithErrors // error: not resolving this module, because of error in imported module
  datatype Color = Artic | Mint(u: TypeDoesNotExist) | Lilac // no error reported here
}

module ClientOfErroneousModule4 {
  import ModuleWithErrors // no additional error reported here, because this module proper is empty
  module InnerModule {
    method M() {
      var u: int := true; // error: cannot assign bool to int
    }
  }
}

module ClientOfErroneousModule5 {
  import ModuleWithErrors // error: not resolving this module, because of error in imported module
  module InnerModule {
    method M() {
      var u: int := true; // error: cannot assign bool to int
    }
  }
  newtype MyInt = int {
    method M() {
      var u: int := true; // no error is reported here
    }
  }
}

module ClientOfErroneousModule6 {
  import ModuleWithErrors
  trait EverythingHasTheSameName<X> extends object { }
  class EverythingHasTheSameName<X> { } // error: duplicate name
  datatype EverythingHasTheSameName<X> = Y // error: duplicate name
}

module ClientOfErroneousModule7 {
  import ModuleWithErrors // error: not resolving this module, because of error in imported module
  trait A<X, X> { } // no error reported here
  class B<Y, Y> { } // no error reported here
  datatype C<Z, Z> = R // no error reported here
}

module FacadeOfErroneousModuleWithMatch {
  module Template {
    datatype Packet = Packet(UndeclaredType)  // error: UndeclaredType
    datatype Color = Red | Blue
    function F(c: Color): int {
      match c  // this once caused crash
      case Red => 0
      case Blue => 1
    }
  }

  abstract module ClientModule {
    import T : Template
  }
}

// Template fails to resolve only because its import does, so its abstract clone fails without an error of its own.
module FacadeOfModuleWithMatchAndErroneousImport {
  module Library {
    datatype Packet = Packet(UndeclaredType)  // error: UndeclaredType
  }

  module Template {
    import Library
    export provides Library reveals Color, F  // makes the abstract clone keep the import and the body of F
    datatype Color = Red | Blue
    function F(c: Color): int {
      match c  // this once caused crash
      case Red => 0
      case Blue => 1
    }
  }

  abstract module ClientModule {
    import T : Template
  }
}

module RefinementOfFailedImport {
  module A {}
  import X = A`E  // error: no export set E
  module B refines X {}  // this once caused crash
  module C replaces X {}  // this once caused crash
}

module ImportOfFailedImport {
  import X = BadImportNames.MI  // this once caused crash
  method M() {
    var u: int := true; // no error is reported here
  }
}

module OpenedImportsOfAFailedImport {
  module Lib {}
  module M1 { import N = Lib.Nope }  // error (reported twice): module Nope does not exist
  module M2 { import N = Lib }
  module P { import opened M1 import opened M2 }  // this once caused crash
}
