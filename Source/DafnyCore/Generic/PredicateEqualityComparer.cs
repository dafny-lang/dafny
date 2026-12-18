using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;

namespace DafnyCore.Generic;

public class PredicateEqualityComparer<T> : IEqualityComparer<T> {
  private readonly Func<T, T, bool> comparer;

  public PredicateEqualityComparer(Func<T, T, bool> comparer) {
    this.comparer = comparer;
  }

  public bool Equals(T? a, T? b) {
    if (a is null || b is null) {
      return a is null && b is null;
    }
    return comparer(a, b);
  }

  public int GetHashCode([DisallowNull] T a) {
    return a.GetHashCode();
  }
}