//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

namespace Microsoft.Dafny;

public class DatatypeInclusionBoundedPool : BoundedPool {
  public readonly bool IsFinite;

  public DatatypeInclusionBoundedPool(bool isFinite) : base() {
    IsFinite = isFinite;
  }

  public override PoolVirtues Virtues =>
    (IsFinite ? PoolVirtues.Finite : PoolVirtues.None) | PoolVirtues.IndependentOfAlloc | PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc;
  public override int Preference() => IsFinite ? 2 : 1;
  public override BoundedPool Clone(Cloner cloner) {
    return this;
  }
}
