//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

namespace Microsoft.Dafny;

public class SeqBoundedPool : CollectionBoundedPool {
  public readonly Expression Seq;

  public SeqBoundedPool(Expression seq, Type bvType, Type collectionElementType)
    : base(bvType, collectionElementType, true) {
    Seq = seq;
  }

  public override BoundedPool Clone(Cloner cloner) {
    return new SeqBoundedPool(cloner.CloneExpr(Seq), BoundVariableType, CollectionElementType) { Definedness = Definedness?.Map(cloner.CloneExpr) };
  }
}
