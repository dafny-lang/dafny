//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using System.Numerics;

namespace Microsoft.Dafny;

public class IntBoundedPool : BoundedPool {
  /// <summary>
  /// The bounds on each side that could not be compared statically. The compiled range starts at the largest of the
  /// lower bounds and ends at the smallest of the upper bounds.
  /// </summary>
  public readonly IReadOnlyList<Expression> LowerBounds;
  public readonly IReadOnlyList<Expression> UpperBounds;

  public IntBoundedPool(IReadOnlyList<Expression> lowerBounds, IReadOnlyList<Expression> upperBounds) {
    Contract.Requires(lowerBounds.Count != 0 || upperBounds.Count != 0);
    LowerBounds = lowerBounds;
    UpperBounds = upperBounds;
  }

  public Expression? LowerBound => LowerBounds.FirstOrDefault();
  public Expression? UpperBound => UpperBounds.FirstOrDefault();

  /// <summary>
  /// Folds "bound" as the compiled code computes it, in "int" (see "ExactIntegerRangeBound"), if it consists of
  /// integers only. "ConstantFolder" leaves alone the arithmetic of a constrained newtype, like the "3 + 1" that
  /// "x > 3" gives a "u8", whose result it cannot know to be in the type.
  /// </summary>
  public static BigInteger? Constant(Expression bound) =>
    ExactIntegerRangeBound(bound) is LiteralExpr { Value: BigInteger n } ? n : null;

  /// <summary>
  /// Folds "e" if it consists of integers only. "ConstantFolder" also folds characters and strings, but from the
  /// source text of their literals, escapes and all, and it takes a slice of a string for one of its characters.
  /// </summary>
  static BigInteger? Fold(Expression e) => HasCharOrString(e, []) ? null : ConstantFolder.TryFoldInteger(e);

  static bool HasCharOrString(Expression e, HashSet<ConstantField> constants) {
    e = e.Resolved;
    return e switch {
      LiteralExpr { Value: string } => true,
      MemberSelectExpr { Member: ConstantField { Rhs: { } rhs } constant } => constants.Add(constant) && HasCharOrString(rhs, constants),
      _ => e.SubExpressions.Any(sub => HasCharOrString(sub, constants))
    };
  }

  /// <summary>
  /// Returns "bound" as the compiled code computes it: an expression of type "int" that computes the bound's additions,
  /// subtractions and multiplications, and its divisions by constants, in "int", and leaves out the conversions between
  /// them. Bounds discovery adds 1 for "x <= e", moves terms across an inequality, and substitutes for another bound
  /// variable a bound that the variable itself never reaches, any of which can take the result out of the range of the
  /// bound's type, and the compiled code computes a bound before it checks the conjuncts that keep the bound's own
  /// arithmetic in range. Every other subexpression is computed in its own type and converted.
  /// </summary>
  public static Expression ExactIntegerRangeBound(Expression bound) {
    bound = bound.Resolved;
    Expression exact;
    if (bound is BinaryExpr bin && bound.Type.IsNumericBased(Type.NumericPersuasion.Int) && ComputedInInt(bin)) {
      exact = new BinaryExpr(bin.Origin, bin.Op, ExactIntegerRangeBound(bin.E0), ExactIntegerRangeBound(bin.E1)) {
        ResolvedOp = bin.ResolvedOp,
        Type = Type.Int
      };
    } else if (bound is ConversionExpr conversion && conversion.E.Type.IsNumericBased(Type.NumericPersuasion.Int) &&
               bound.Type.IsNumericBased(Type.NumericPersuasion.Int)) {
      return ExactIntegerRangeBound(conversion.E);
    } else {
      exact = bound.Type.IsIntegerType ? bound : new ConversionExpr(bound.Origin, bound, Type.Int) { Type = Type.Int };
    }
    return Fold(exact) is { } n ? new LiteralExpr(bound.Origin, n) { Type = Type.Int } : exact;
  }

  static bool ComputedInInt(BinaryExpr bin) =>
    bin.ResolvedOp switch {
      BinaryExpr.ResolvedOpcode.Add or BinaryExpr.ResolvedOpcode.Sub or BinaryExpr.ResolvedOpcode.Mul => true,
      BinaryExpr.ResolvedOpcode.Div => Constant(bin.E1) is { IsZero: false },
      _ => false
    };

  public override PoolVirtues Virtues {
    get {
      if (LowerBound != null && UpperBound != null) {
        return PoolVirtues.Finite | PoolVirtues.Enumerable | PoolVirtues.IndependentOfAlloc | PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc;
      } else {
        return PoolVirtues.Enumerable | PoolVirtues.IndependentOfAlloc | PoolVirtues.IndependentOfAlloc_or_ExplicitAlloc;
      }
    }
  }
  public override int Preference() => LowerBound != null && UpperBound != null ? 5 : 4;

  public override BoundedPool Clone(Cloner cloner) {
    return new IntBoundedPool(LowerBounds.Select(cloner.CloneExpr).ToList(), UpperBounds.Select(cloner.CloneExpr).ToList());
  }
}
