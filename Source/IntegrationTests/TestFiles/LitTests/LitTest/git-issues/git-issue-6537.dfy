// RUN: %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Both assertions need the prelude to say that every item of a map or imap is a pair.

method MapItems() {
  assert map[1 := 2].Items == {(1, 2)};
}

method IMapItems() {
  assert imap[1 := 2].Items == iset{(1, 2)};
}
