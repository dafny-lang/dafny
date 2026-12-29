//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

namespace Microsoft.Dafny;

public class SetBoundedPool : CollectionBoundedPool {
  public readonly Expression Set;

  public SetBoundedPool(Expression set, Type bvType, Type collectionElementType, bool isFiniteCollection)
    : base(bvType, collectionElementType, isFiniteCollection) {
    Set = set;
  }

  public override BoundedPool Clone(Cloner cloner) {
    return new SetBoundedPool(cloner.CloneExpr(Set), BoundVariableType, CollectionElementType, IsFiniteCollection) { Definedness = Definedness?.Map(cloner.CloneExpr) };
  }
}
