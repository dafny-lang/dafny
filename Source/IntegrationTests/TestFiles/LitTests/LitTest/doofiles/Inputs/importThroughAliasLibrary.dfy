module X {
  module Y {
    const c := 1
  }

  module W {
    export E provides c
    const c := 1
  }
}
