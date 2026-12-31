//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

namespace Dafny;

public class ExplicitAllocatedBoundedPool : BoundedPool {
  public readonly Type Type;
  public ExplicitAllocatedBoundedPool(Type t) {
    Type = t;
  }
  public override PoolVirtues Virtues =>
    (Type.IsRefType ? PoolVirtues.Finite : PoolVirtues.None) | PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc;
  public override int Preference() => 0;
  public override BoundedPool Clone(Cloner cloner) {
    return this;
  }
}
