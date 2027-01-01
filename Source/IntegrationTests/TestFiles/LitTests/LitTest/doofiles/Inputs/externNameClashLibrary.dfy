module L {
  const c := 1
}

module {:extern "N"} K {
  const c := 2
}

module {:extern "X"} A {
  const c := 3
}
