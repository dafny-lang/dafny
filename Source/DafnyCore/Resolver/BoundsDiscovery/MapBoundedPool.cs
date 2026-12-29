//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

namespace Microsoft.Dafny;

public class MapBoundedPool : CollectionBoundedPool {
  public readonly Expression Map;

  public MapBoundedPool(Expression map, Type bvType, Type collectionElementType, bool isFiniteCollection)
    : base(bvType, collectionElementType, isFiniteCollection) {
    Map = map;
  }
  public override BoundedPool Clone(Cloner cloner) {
    return new MapBoundedPool(cloner.CloneExpr(Map), BoundVariableType, CollectionElementType, IsFiniteCollection) { Definedness = Definedness?.Map(cloner.CloneExpr) };
  }
}
