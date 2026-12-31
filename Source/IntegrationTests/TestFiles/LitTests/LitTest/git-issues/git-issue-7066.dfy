// RUN: %verify --unicode-char true "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A non-BMP character in a verbatim string literal is one char, as in a standard one.
method M() {
  assert @"😀" == "😀" == "\U{1F600}";
  assert @"a""😀" == "a\"\U{1F600}";
}
