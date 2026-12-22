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

  public static BoundedPool? GetBest(List<BoundedPool> bounds) {
    bounds = CombineIntegerBounds(bounds);
    BoundedPool? best = null;
    foreach (var bound in bounds) {
      if (best is IntBoundedPool ibp0 && bound is IntBoundedPool ibp1) {
        best = new IntBoundedPool(
          ChooseBestIntegerBound(ibp0.LowerBound, ibp1.LowerBound, true),
          ChooseBestIntegerBound(ibp0.UpperBound, ibp1.UpperBound, false));
      } else if (best == null || bound.Preference() > best.Preference()) {
        best = bound;
      }
    }
    return best;
  }

  static Expression? ChooseBestIntegerBound(Expression? a, Expression? b, bool pickMax) {
    if (a == null || b == null) {
      return a ?? b;
    }

    if (Expression.IsIntLiteral(a, out var aa) && Expression.IsIntLiteral(b, out var bb)) {
      var x = pickMax ? BigInteger.Max(aa, bb) : BigInteger.Min(aa, bb);
      return new LiteralExpr(a.Origin, x) { Type = a.Type };
    }
    // we don't know how to determine which of "a" or "b" is better, so we'll just return "a"
    // (better would be to return an expression that computes to the minimum of "a" and "b")
    return a;
  }

  /// <summary>
  /// Returns whether evaluating "expr" cannot fail, as a division by a variable, a shift, a call, an index, the
  /// initializer of a constant field, a conversion from a floating-point type or to a type other than "int", or
  /// arithmetic that can overflow such a type, which some targets trap, can. A call can fail without a "requires" too,
  /// where the type of a parameter is constrained or a "by method" body halts.
  /// </summary>
  internal static bool CannotFail(Expression expr) {
    expr = expr.Resolved;
    return expr switch {
      LiteralExpr or IdentifierExpr or ThisExpr => true,
      MemberSelectExpr { Member: Field and not DatatypeDestructor and not ConstantField { Rhs: not null } } select =>
        CannotFail(select.Obj) && (!select.Obj.Type.IsRefType || select.Obj.Type.IsNonNullRefType),
      UnaryOpExpr {
        ResolvedOp: UnaryOpExpr.ResolvedOpcode.SeqLength or UnaryOpExpr.ResolvedOpcode.SetCard
        or UnaryOpExpr.ResolvedOpcode.MultiSetCard or UnaryOpExpr.ResolvedOpcode.MapCard or UnaryOpExpr.ResolvedOpcode.BoolNot
      } unary => CannotFail(unary.E),
      ConversionExpr conversion => conversion.Type.IsIntegerType &&
        !conversion.E.Type.IsNumericBased(Type.NumericPersuasion.Float) && CannotFail(conversion.E),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Div or BinaryExpr.ResolvedOpcode.Mod } binary =>
        Expression.IsIntLiteral(binary.E1, out var divisor) &&
        (binary.Type.IsIntegerType ? !divisor.IsZero : divisor.Sign > 0) && CannotFail(binary.E0),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Add or BinaryExpr.ResolvedOpcode.Sub or BinaryExpr.ResolvedOpcode.Mul } binary
        when !binary.Type.IsIntegerType => false,
      BinaryExpr { ResolvedOp: not (BinaryExpr.ResolvedOpcode.LeftShift or BinaryExpr.ResolvedOpcode.RightShift) } binary =>
        CannotFail(binary.E0) && CannotFail(binary.E1),
      ITEExpr ite => CannotFail(ite.Test) && CannotFail(ite.Thn) && CannotFail(ite.Els),
      _ => false
    };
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
      others.Add(new IntBoundedPool(lowerBounds[i].LowerBound, upperBounds[i].UpperBound));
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