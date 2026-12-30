abstract module ParametersSignature {
  const n: nat
}

abstract module Base {
  import P : ParametersSignature
  function Get(): nat { P.n }
}

module Impl refines Base {
  module P refines ParametersSignature {
    const n: nat := 5
  }

  module Other {
    const z := 1
  }
}
