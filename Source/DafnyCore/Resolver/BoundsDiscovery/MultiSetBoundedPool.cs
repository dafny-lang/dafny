//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

namespace Microsoft.Dafny;

public class MultiSetBoundedPool : CollectionBoundedPool {
  public readonly Expression MultiSet;

  public MultiSetBoundedPool(Expression multiset, Type bvType, Type collectionElementType)
    : base(bvType, collectionElementType, true) {
    MultiSet = multiset;
  }

  public override BoundedPool Clone(Cloner cloner) {
    return new MultiSetBoundedPool(cloner.CloneExpr(MultiSet), BoundVariableType, CollectionElementType) { Definedness = Definedness?.Map(cloner.CloneExpr) };
  }
}
