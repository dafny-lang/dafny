using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Microsoft.Dafny;

interface IAmbiguousThing<Thing> {
  /// <summary>
  /// Returns a plural number of non-null Thing's
  /// </summary>
  ISet<Thing> Pool { get; }
}

class AmbiguousThingHelper<Thing> where Thing : class {
  public static Thing Create(Thing a, Thing b, IEqualityComparer<Thing> eq, Func<ISet<Thing>, Thing> ambiguous) {
    if (eq.Equals(a, b)) {
      return a;
    }

    ISet<Thing> sa = a is IAmbiguousThing<Thing> ? ((IAmbiguousThing<Thing>)a).Pool : new HashSet<Thing>()
    {
      a
    };
    ISet<Thing> sb = b is IAmbiguousThing<Thing> ? ((IAmbiguousThing<Thing>)b).Pool : new HashSet<Thing>()
    {
      b
    };
    var union = new HashSet<Thing>(sa.Union(sb, eq));
    if (sa.Count == union.Count) {
      // sb is a subset of sa
      return a;
    } else if (sb.Count == union.Count) {
      // sa is a subset of sb
      return b;
    } else {
      Contract.Assert(2 <= union.Count);
      return ambiguous(union);
    }
  }

  public static string Name(ISet<Thing> s, Func<Thing, string> name) {
    Contract.Requires(s.Count != 0);
    return string.Join("/", s.Select(name));
  }

  public static string ModuleNames(IAmbiguousThing<Thing> amb, Func<Thing, string> moduleName) {
    return string.Join(", ", amb.Pool.Select(moduleName));
  }
}