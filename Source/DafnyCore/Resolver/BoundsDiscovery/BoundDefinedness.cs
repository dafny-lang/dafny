//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System;
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// The context in which the bound of a variable is defined, for compiled code.
///
/// The verifier checks each conjunct of a range only where the conjuncts to its left hold, for given values of all of the
/// variables. Compiled code takes the bound of a variable from a conjunct and evaluates it before the later variables have
/// values. In "set i: nat, j: Odd | j &lt; k &amp;&amp; i &lt; 100 / (k - 1)" the bound of "i" is defined only if some "j" satisfies
/// "j &lt; k". So where evaluating a bound can fail, the compiled code first evaluates the condition
/// "exists j: Odd :: j &lt; k". If that is false, then no values satisfy the range, and the variable gets no values.
/// </summary>
public class BoundDefinedness {
  /// <summary>
  /// The conjuncts to the left of the one that has the bound, without those that are known to hold because of the values that
  /// the variables before this one can have
  /// </summary>
  private readonly List<Expression> before;
  /// <summary>
  /// Conjuncts to the right whose evaluation cannot fail. They can give bounds for the variables in "before".
  /// </summary>
  private readonly List<Expression> after;

  private BoundDefinedness(List<Expression> before, List<Expression> after) {
    this.before = before;
    this.after = after;
  }

  public BoundDefinedness Map(Func<Expression, Expression> f) => new(before.ConvertAll(e => f(e)), after.ConvertAll(e => f(e)));

  /// <summary>
  /// Records the contexts in "pools", which are the best pools of "variables" for the normalized "conjuncts", of which the
  /// first "typeConjuncts" come from the types of the variables. Compiled code checks those for each value of a variable
  /// before it gives a value to the next one.
  /// </summary>
  public static void Record<VT>(List<VT> variables, List<Expression> conjuncts, int typeConjuncts, List<BoundedPool?> pools)
    where VT : IVariable {
    for (var i = 0; i < variables.Count; i++) {
      if (pools[i] is not { } pool || FallibleSource(pool) is var source && source <= typeConjuncts) {
        continue;
      }
      var before = Enumerable.Range(typeConjuncts, source - typeConjuncts)
        .Where(position => !pools.Take(i).Any(earlier => Implies(earlier, position)))
        .Select(position => conjuncts[position]).ToList();
      if (before.Count != 0) {
        pool.Definedness = new BoundDefinedness(before, conjuncts.Skip(source + 1).Where(CannotFail).ToList());
      }
    }
  }

  /// <summary>
  /// Returns the position of the last conjunct that contributes to a bound of "pool" whose evaluation can fail, or -1.
  /// </summary>
  private static int FallibleSource(BoundedPool pool) {
    int Position(Expression? bound, (int Position, bool Implied) source) => bound == null || CannotFail(bound) ? -1 : source.Position;
    return pool switch {
      IntBoundedPool b => Math.Max(Position(b.LowerBound, b.LowerSource), Position(b.UpperBound, b.UpperSource)),
      ExactBoundedPool b => Position(b.E, b.Source),
      SetBoundedPool b => Position(b.Set, b.Source),
      MultiSetBoundedPool b => Position(b.MultiSet, b.Source),
      SubSetBoundedPool b => Position(b.UpperBound, b.Source),
      MapBoundedPool b => Position(b.Map, b.Source),
      SeqBoundedPool b => Position(b.Seq, b.Source),
      _ => -1
    };
  }

  /// <summary>
  /// Returns whether each value that compiled code enumerates from "pool" satisfies the conjunct at "position".
  /// </summary>
  private static bool Implies(BoundedPool? pool, int position) => pool is IntBoundedPool range
    ? range.LowerSource == (position, true) || range.UpperSource == (position, true)
    : pool?.Source == (position, true);

  /// <summary>
  /// Returns the condition under which compiled code may evaluate the bound of "variables[index]", when it has values for
  /// the variables before that one, or null if it always may. "conjunctsAreTested" says that the code tests the conjuncts that
  /// mention only those variables before this, except for those that have to wait for later variables.
  /// </summary>
  public static Expression? Guard(BoundedPool pool, IEnumerable<IVariable> variables, int index, bool conjunctsAreTested) {
    return Guard(pool, variables.Skip(index).ToList(), conjunctsAreTested, out _);
  }

  private static Expression? Guard(BoundedPool pool, List<IVariable> pending, bool conjunctsAreTested, out bool isExact) {
    isExact = true;
    if (pool.Definedness is not { } definedness) {
      return null;
    }
    var before = conjunctsAreTested ? definedness.before.Where(c => Mentions(c, pending)).ToList() : definedness.before;
    return SomeValuesSatisfy(before, definedness.after, pending, out isExact);
  }

  /// <summary>
  /// Returns a condition that holds if there are values for the variables "pending" that satisfy all of "conjuncts", each of
  /// which need only be defined where the ones before it hold. If the condition does not hold, then no values satisfy both
  /// "conjuncts" and "others", whose evaluation cannot fail. Returns null if the condition is "true".
  ///
  /// The condition has to enumerate the variables. Those for which there is no finite set of values are left out, together
  /// with the conjuncts that mention them. Then "isExact" is false, and the condition may hold without such values.
  /// </summary>
  public static Expression? SomeValuesSatisfy(List<Expression> conjuncts, List<Expression> others, List<IVariable> pending,
    out bool isExact) {
    isExact = true;
    while (true) {
      var variables = pending.Where(v => conjuncts.Exists(c => Mentions(c, [v]))).ToList();
      if (variables.Count == 0) {
        return Conjunction(conjuncts);
      }

      var originals = new Dictionary<BoundVar, IVariable>();
      var substitution = new Dictionary<IVariable, Expression>();
      var boundVars = new List<BoundVar>();
      foreach (var variable in variables) {
        var boundVar = new BoundVar(variable.Origin, variable.Name, variable.Type);
        boundVars.Add(boundVar);
        originals.Add(boundVar, variable);
        substitution.Add(variable, new IdentifierExpr(variable.Origin, boundVar));
      }
      var substituter = new Substituter(null, substitution, new Dictionary<TypeParameter, Type>());
      var withoutVariables = conjuncts.TakeWhile(c => !Mentions(c, variables)).ToList();
      var helpful = others.Where(c => Mentions(c, variables) && !Mentions(c, pending.Except(variables).ToList()));
      var body = Conjunction(conjuncts.Skip(withoutVariables.Count).Concat(helpful).Select(substituter.Substitute).ToList())!;
      var bounds = ModuleResolver.DiscoverBestBounds_MultipleVars_AllowReordering(boundVars, body, true);

      var missing = BoundedPool.MissingBounds(boundVars, bounds, BoundedPool.PoolVirtues.Finite | BoundedPool.PoolVirtues.Enumerable);
      for (var i = 0; i < boundVars.Count; i++) {
        if (!missing.Contains(boundVars[i])) {
          Guard(bounds[i]!, boundVars.Skip(i).ToList<IVariable>(), false, out var boundIsExact);
          if (!boundIsExact) {
            missing.Add(boundVars[i]);
          }
        }
      }
      if (missing.Count == 0) {
        withoutVariables.Add(new ExistsExpr(body.Origin, boundVars, null, body) { Type = Type.Bool, Bounds = bounds });
        return Conjunction(withoutVariables);
      }

      // Later conjuncts may be defined only where the ones that are left out hold.
      isExact = false;
      var leftOut = missing.ConvertAll(v => originals[v]);
      var remaining = new List<Expression>();
      var complete = true;
      foreach (var conjunct in conjuncts) {
        if (Mentions(conjunct, leftOut)) {
          complete = false;
        } else if (complete || CannotFail(conjunct)) {
          remaining.Add(conjunct);
        }
      }
      conjuncts = remaining;
    }
  }

  private static bool Mentions(Expression expr, List<IVariable> variables) {
    return variables.Count != 0 && ModuleResolver.FreeVariables(expr).Overlaps(variables);
  }

  private static Expression? Conjunction(List<Expression> conjuncts) {
    return conjuncts.Count == 0 ? null : conjuncts.Aggregate((a, b) => Expression.CreateAnd(a, b));
  }

  /// <summary>
  /// Returns "end", one end of a range of integers, if "guard" holds, and 0 otherwise. So the range is empty where "guard"
  /// does not hold, or, if its other end is null, a part of the integers.
  /// </summary>
  public static Expression? GuardedEnd(Expression? guard, Expression? end) {
    if (guard == null || end == null || (Expression.IsIntLiteral(end, out var value) && value.IsZero)) {
      return end;
    }
    var zero = new LiteralExpr(end.Origin, 0) { Type = end.Type };
    return new ITEExpr(guard.Origin, false, guard, end, zero) { Type = end.Type };
  }

  /// <summary>
  /// Returns an expression for "collection" if "guard" holds, and for an empty collection otherwise.
  /// </summary>
  public static Expression GuardedCollection(Expression? guard, Expression collection) {
    if (guard == null) {
      return collection;
    }
    var origin = collection.Origin;
    var type = collection.Type.NormalizeToAncestorType();
    Expression empty = type switch {
      SetType setType => new SetDisplayExpr(origin, setType.Finite, []),
      MultiSetType => new MultiSetDisplayExpr(origin, []),
      MapType mapType => new MapDisplayExpr(origin, mapType.Finite, []),
      _ => new SeqDisplayExpr(origin, [])
    };
    empty.Type = type;
    return new ITEExpr(guard.Origin, false, guard, collection, empty) { Type = type };
  }

  /// <summary>
  /// Returns whether "expr" can be evaluated where the conjuncts before it need not hold. That is not so for a division by a
  /// variable, an index, a call of a function with a precondition or a constrained parameter, or arithmetic that can leave
  /// the range of its type. The answer is "false" for any expression that is not known here.
  /// </summary>
  public static bool CannotFail(Expression expr) {
    expr = expr.Resolved;
    return expr switch {
      LiteralExpr or IdentifierExpr or ThisExpr => true,
      MemberSelectExpr { Member: DatatypeDestructor destructor } select =>
        destructor.EnclosingClass is IndDatatypeDecl datatype && destructor.EnclosingCtors.Count == datatype.Ctors.Count &&
        CannotFail(select.Obj),
      MemberSelectExpr { Member: DatatypeDiscriminator } select => CannotFail(select.Obj),
      MemberSelectExpr { Member: SpecialField { SpecialId: SpecialField.ID.Keys or SpecialField.ID.Values or SpecialField.ID.Items } } select =>
        CannotFail(select.Obj),
      MemberSelectExpr { Member: SpecialField } select => select.Obj.Type.IsArrayType && IsDefinedReceiver(select.Obj),
      MemberSelectExpr { Member: Field { IsStatic: true } } => true,
      MemberSelectExpr { Member: Field } select => IsDefinedReceiver(select.Obj),
      UnaryOpExpr {
        ResolvedOp: UnaryOpExpr.ResolvedOpcode.SeqLength or UnaryOpExpr.ResolvedOpcode.SetCard
          or UnaryOpExpr.ResolvedOpcode.MultiSetCard or UnaryOpExpr.ResolvedOpcode.MapCard or UnaryOpExpr.ResolvedOpcode.BoolNot
      } unary => CannotFail(unary.E),
      ConversionExpr conversion => conversion.Type.IsIntegerType &&
        conversion.E.Type.IsNumericBased(Type.NumericPersuasion.Int) && CannotFail(conversion.E),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Add or BinaryExpr.ResolvedOpcode.Sub or BinaryExpr.ResolvedOpcode.Mul } binary =>
        (binary.Type.IsIntegerType || binary.Type.IsRealType || binary.Type.IsBitVectorType) && CannotFail(binary.E0) && CannotFail(binary.E1),
      BinaryExpr { ResolvedOp: BinaryExpr.ResolvedOpcode.Div or BinaryExpr.ResolvedOpcode.Mod } binary =>
        binary.Type.IsIntegerType && Expression.IsIntLiteral(binary.E1, out var divisor) && !divisor.IsZero && CannotFail(binary.E0),
      BinaryExpr binary => IsTotal(binary.ResolvedOp) && CannotFail(binary.E0) && CannotFail(binary.E1),
      SetDisplayExpr or MultiSetDisplayExpr or SeqDisplayExpr => expr.SubExpressions.All(CannotFail),
      MultiSetFormingExpr forming => CannotFail(forming.E),
      DatatypeValue value => value.Arguments.All(CannotFail),
      FunctionCallExpr call => call.Function is { Req.Count: 0, Body: not null, ByMethodBody: null } && (call.Function.IsStatic || IsDefinedReceiver(call.Receiver)) &&
        call.Function.Ins.Zip(call.Args).All(pair => CannotFail(pair.Second) &&
          pair.Second.Type.Equals(pair.First.Type.Subst(call.GetTypeArgumentSubstitutions()), true)),
      _ => false
    };
  }

  private static bool IsTotal(BinaryExpr.ResolvedOpcode op) => op is
    BinaryExpr.ResolvedOpcode.Iff or BinaryExpr.ResolvedOpcode.Imp or BinaryExpr.ResolvedOpcode.And or BinaryExpr.ResolvedOpcode.Or
    or BinaryExpr.ResolvedOpcode.EqCommon or BinaryExpr.ResolvedOpcode.NeqCommon
    or BinaryExpr.ResolvedOpcode.Lt or BinaryExpr.ResolvedOpcode.Le or BinaryExpr.ResolvedOpcode.Ge or BinaryExpr.ResolvedOpcode.Gt
    or BinaryExpr.ResolvedOpcode.BitwiseAnd or BinaryExpr.ResolvedOpcode.BitwiseOr or BinaryExpr.ResolvedOpcode.BitwiseXor
    or (>= BinaryExpr.ResolvedOpcode.LtChar and <= BinaryExpr.ResolvedOpcode.MapSubtraction);

  private static bool IsDefinedReceiver(Expression receiver) =>
    CannotFail(receiver) && (!receiver.Type.IsRefType || receiver.Type.IsNonNullRefType || receiver.Resolved is ThisExpr);
}
