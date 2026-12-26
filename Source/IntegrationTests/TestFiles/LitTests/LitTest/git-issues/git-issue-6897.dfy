// RUN: %exits-with 4 %build --allow-deprecation "%s" > "%t"
// RUN: %exits-with 4 %build --allow-deprecation --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %run --no-verify --allow-deprecation --target cs "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A module that has a loop in an iterator can be refined. Before, the clone of the loop kept the yield count that
// resolution adds to its decreases clause, which gave a resolution error.
// The test uses "build", since "verify" skips refining iterators (issue 6787).

module A {
  iterator Count(n: nat) yields (x: nat)
    yield ensures x < n
  {
    var i := 0;
    while i < n
      invariant i <= n
    {
      x := i;
      yield;
      i := i + 1;
    }
  }

  iterator Kinds(n: nat) yields (x: nat) {
    for i := 0 to n
      invariant |xs| == i
    {
      yield i;
    }
    var j := n;
    while
      invariant 0 <= j <= n && |xs| == n + n - j
      decreases j
    {
      case j > 0 =>
        yield j;
        j := j - 1;
    }
  }

  // A loop may go on forever if it yields. So the yield count comes first in what it decreases.
  iterator Forever() yields (x: nat) {
    var i := 0;
    while true
      decreases 0
    {
      yield i;
      i := i + 1;
      assert true;
    }
  }
}

module Same refines A { }

module B refines A {
  iterator Count ... {
    ...;
    while ...
      invariant i == |xs|
    {
      ...;
    }
    assert |xs| >= n;
  }

  iterator Kinds ... {
    ...;
    assert |xs| == n + n;
    assert |xs| == n;  // error
  }

  iterator Forever ... {
    ...;
    while ...
      invariant i == |xs|
    {
      ...;
      assert ...;
    }
  }
}

method Main()
  decreases *
{
  var iter := new Same.Count(3);
  var more := iter.MoveNext();
  while more
    invariant more ==> iter.Valid() && fresh(iter._new) && fresh(iter)
    decreases *
  {
    print iter.x, " ";
    more := iter.MoveNext();
  }
  print "done\n";
}
