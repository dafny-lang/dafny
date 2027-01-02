// RUN: %run --target py "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A set comprehension iterates, and so prints, in the order of the same set built by adding each element with +.
// The elements share slots of Python's hash tables, 736 repeats at 4 elements, and the set grows past 8 and 16.

method Main() {
  var xs := [1088, 128, 1152, 736, 736, 512, 64, 544, 256, 640, 288, 800, 320, 384, 960, 0, 416, 96];
  var s := {};
  for i := 0 to |xs| {
    s := s + {xs[i]};
  }
  print s, "\n";
  print set x | x in xs, "\n";
}
