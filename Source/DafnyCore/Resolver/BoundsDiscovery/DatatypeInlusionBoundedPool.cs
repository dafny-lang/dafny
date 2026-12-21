//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------
#nullable disable

namespace Microsoft.Dafny;

public class DatatypeInclusionBoundedPool : BoundedPool {
  public readonly bool IsFinite;
  public readonly Type /*?*/ BoundTypeThatMayHoldInfiniteCollection;

  public DatatypeInclusionBoundedPool(bool isIndDatatype, Type boundType) : base() {
    if (isIndDatatype && boundType.MayInvolveInfiniteCollection) {
      BoundTypeThatMayHoldInfiniteCollection = boundType;
    }
    IsFinite = isIndDatatype && BoundTypeThatMayHoldInfiniteCollection == null;
  }

  /// <summary>
  /// For an error message about a variable whose best bound is "pool": why that bound is not finite, if it is a rank
  /// bound below a value whose type may hold an iset or imap, and "" otherwise
  /// </summary>
  public static string WhyNotFinite(BoundedPool /*?*/ pool) {
    return pool is DatatypeInclusionBoundedPool { BoundTypeThatMayHoldInfiniteCollection: { } type }
      ? $" (a rank bound below a value of type '{type}' is not finite, because that type may hold an imap or iset)"
      : "";
  }

  public override PoolVirtues Virtues =>
    (IsFinite ? PoolVirtues.Finite : PoolVirtues.None) | PoolVirtues.IndependentOfAlloc | PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc;
  public override int Preference() => IsFinite ? 2 : 1;
  public override BoundedPool Clone(Cloner cloner) {
    return this;
  }
}
