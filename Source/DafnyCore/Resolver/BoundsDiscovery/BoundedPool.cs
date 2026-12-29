//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Numerics;

namespace Microsoft.Dafny;

public abstract class BoundedPool : ICloneable<BoundedPool> {
  [Flags]
  public enum PoolVirtues {
    None = 0,
    Finite = 1,
    Enumerable = 2,
    IndependentOfAlloc = 4,
    IndependentOfAlloc_or_ExplicitAlloc = 8
  }

  public abstract PoolVirtues Virtues { get; }

  /// <summary>
  /// A higher preference is better.
  /// A preference below 2 is a last-resort bounded pool. Bounds discovery will not consider
  /// such a pool to be final until there are no other choices.
  ///
  /// For easy reference, here is the BoundedPool hierarchy and their preference levels:
  ///
  /// 0: AllocFreeBoundedPool
  /// 0: ExplicitAllocatedBoundedPool
  /// 0: SpecialAllocIndependenceAllocatedBoundedPool
  /// 0: OlderBoundedPool
  ///
  /// 1: WiggleWaggleBound
  /// 1: DatatypeInclusionBoundedPool that is not finite
  ///
  /// 2: SuperSetBoundedPool
  /// 2: DatatypeInclusionBoundedPool that is finite
  ///
  /// 3: SubSetBoundedPool
  ///
  /// 4: IntBoundedPool with one bound
  /// 5: IntBoundedPool with both bounds
  /// 5: CharBoundedPool
  ///
  /// 8: DatatypeBoundedPool
  ///
  /// 10: CollectionBoundedPool
  ///     - SetBoundedPool
  ///     - MultiSetBoundedPool
  ///     - MapBoundedPool
  ///     - SeqBoundedPool
  ///
  /// 14: BoolBoundedPool
  ///
  /// 15: ExactBoundedPool
  /// </summary>
  public abstract int Preference(); // higher is better

  /// <summary>
  /// The position, among the conjuncts that bounds discovery looked at, of the last conjunct that this pool comes from, or -1
  /// if it comes from the type of the variable, and whether every value of this pool satisfies that conjunct. That is not so
  /// if the bound was obtained by replacing a later variable in the conjunct by a bound of that variable.
  /// </summary>
  internal (int Position, bool Implied) Source = (-1, true);

  /// <summary>
  /// What has to hold for evaluating the bound of this pool, or null if that cannot fail. Only the compiler uses this.
  /// </summary>
  internal BoundDefinedness? Definedness;

  public static BoundedPool? GetBest(List<BoundedPool> bounds) {
    bounds = CombineIntegerBounds(bounds);
    BoundedPool? best = null;
    foreach (var bound in bounds) {
      if (best is IntBoundedPool ibp0 && bound is IntBoundedPool ibp1) {
        var (lower, lowerSource) = ChooseBestIntegerBound((ibp0.LowerBound, ibp0.LowerSource), (ibp1.LowerBound, ibp1.LowerSource), true);
        var (upper, upperSource) = ChooseBestIntegerBound((ibp0.UpperBound, ibp0.UpperSource), (ibp1.UpperBound, ibp1.UpperSource), false);
        best = new IntBoundedPool(lower, upper) { LowerSource = lowerSource, UpperSource = upperSource };
      } else if (best == null || bound.Preference() > best.Preference()) {
        best = bound;
      }
    }
    return best;
  }

  static (Expression? Bound, (int Position, bool Implied) Source) ChooseBestIntegerBound(
    (Expression? Bound, (int Position, bool Implied) Source) a, (Expression? Bound, (int Position, bool Implied) Source) b, bool pickMax) {
    if (a.Bound == null || b.Bound == null) {
      return a.Bound == null ? b : a;
    }

    if (Expression.IsIntLiteral(a.Bound, out var aa) && Expression.IsIntLiteral(b.Bound, out var bb)) {
      var x = pickMax ? BigInteger.Max(aa, bb) : BigInteger.Min(aa, bb);
      return (new LiteralExpr(a.Bound.Origin, x) { Type = a.Bound.Type }, x == bb ? b.Source : a.Source);
    }
    // we don't know how to determine which of "a" or "b" is better, so we'll just return "a"
    // (better would be to return an expression that computes to the minimum of "a" and "b")
    return a;
  }

  public static List<VT> MissingBounds<VT>(List<VT> vars, List<BoundedPool?>? bounds, PoolVirtues requiredVirtues) where VT : IVariable {
    Contract.Requires(bounds == null || vars.Count == bounds.Count);
    var missing = new List<VT>();
    for (var i = 0; i < vars.Count; i++) {
      if (bounds?[i] is not { } bound ||
          (bound.Virtues & requiredVirtues) != requiredVirtues ||
          ((requiredVirtues & PoolVirtues.Enumerable) != 0 && !bound.IsCompilable(vars[i].Type))) {
        missing.Add(vars[i]);
      }
    }
    return missing;
  }

  public static List<bool> HasBounds(List<BoundedPool?> bounds, PoolVirtues requiredVirtues = PoolVirtues.None) {
    Contract.Ensures(Contract.Result<List<bool>>().Count == bounds.Count);
    return bounds.ConvertAll(bound => bound != null && (bound.Virtues & requiredVirtues) == requiredVirtues);
  }

  static List<BoundedPool> CombineIntegerBounds(List<BoundedPool> bounds) {
    var lowerBounds = new List<IntBoundedPool>();
    var upperBounds = new List<IntBoundedPool>();
    var others = new List<BoundedPool>();
    foreach (var b in bounds) {
      var ib = b as IntBoundedPool;
      if (ib != null && ib.UpperBound == null) {
        lowerBounds.Add(ib);
      } else if (ib != null && ib.LowerBound == null) {
        upperBounds.Add(ib);
      } else {
        others.Add(b);
      }
    }
    // pair up the bounds
    var n = Math.Min(lowerBounds.Count, upperBounds.Count);
    for (var i = 0; i < n; i++) {
      others.Add(new IntBoundedPool(lowerBounds[i].LowerBound, upperBounds[i].UpperBound) {
        LowerSource = lowerBounds[i].LowerSource,
        UpperSource = upperBounds[i].UpperSource
      });
    }
    for (var i = n; i < lowerBounds.Count; i++) {
      others.Add(lowerBounds[i]);
    }
    for (var i = n; i < upperBounds.Count; i++) {
      others.Add(upperBounds[i]);
    }
    return others;
  }

  public virtual bool IsCompilable(Type boundVariableType) =>
    ExpressionTester.IsTypeTestCompilable(boundVariableType.NormalizeToAncestorType(), boundVariableType);

  public abstract BoundedPool Clone(Cloner cloner);
}