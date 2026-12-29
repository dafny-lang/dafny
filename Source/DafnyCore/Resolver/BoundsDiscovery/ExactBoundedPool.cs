//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

namespace Microsoft.Dafny;

public class ExactBoundedPool : BoundedPool {
  public readonly Expression E;
  public ExactBoundedPool(Expression e) {
    E = e;
  }
  public override PoolVirtues Virtues =>
    PoolVirtues.Finite | PoolVirtues.Enumerable | PoolVirtues.IndependentOfAlloc | PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc;
  public override int Preference() => 15;  // the best of all bounds

  public override BoundedPool Clone(Cloner cloner) {
    return new ExactBoundedPool(cloner.CloneExpr(E)) { Definedness = Definedness?.Map(cloner.CloneExpr) };
  }
}
