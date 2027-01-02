using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Dafny;

/// <summary>
/// When an actual parameter is omitted for a formal with a default value, the positional resolved
/// version of the actual parameter will have a DefaultValueExpression value. This has three
/// advantages:
/// * It allows the entire module to be resolved before any substitutions take place.
/// * It gives a good place to check for default-value expressions that would give rise to an
///   infinite expansion.
/// * It preserves the pre-substitution form, which gives compilers a chance to avoid re-evaluation
///   of actual parameters used in other default-valued expressions.
///
/// Note. Since DefaultValueExpression is a wrapper around another expression and can in several
/// places be expanded according to its ResolvedExpression, it is convenient to make DefaultValueExpression
/// inherit from ConcreteSyntaxExpression. However, there are some places in the code where
/// one then needs to pay attention to DefaultValueExpression's. Such places would be more
/// conspicuous if DefaultValueExpression were not an Expression at all. At the time of this
/// writing, a change to a separate type has shown to be more hassle than the need for special
/// attention to DefaultValueExpression's in some places.
/// </summary>
public abstract class DefaultValueExpression : ConcreteSyntaxExpression {
  private Formal formal;
  private Expression? receiver;
  private Dictionary<IVariable, Expression> substMap;
  public Label? AtLabel; // the label of the two-state call, if any

  protected abstract Dictionary<TypeParameter, Type> GetTypeMap();

  public enum WorkProgress { BeingVisited, Done }

  protected DefaultValueExpression(IOrigin origin, Formal formal, Expression? receiver, Dictionary<IVariable, Expression> substMap)
    : base(origin) {
    Contract.Requires(formal.DefaultValue != null);
    this.formal = formal;
    this.receiver = receiver;
    this.substMap = substMap;
  }

  protected DefaultValueExpression(Cloner cloner, DefaultValueExpression original) : base(cloner, original) {
    if (!cloner.CloneResolvedFields) {
      throw new InvalidOperationException("DefaultValueExpression is created during resolution");
    }
    formal = cloner.CloneFormal(original.formal, true);
    receiver = cloner.CloneExpr(original.receiver);
    substMap = original.substMap;
    AtLabel = cloner.CloneLabel(original.AtLabel, true);
  }

  public void FillIn(ModuleResolver resolver, Dictionary<DefaultValueExpression, WorkProgress> visited) {
    if (visited.TryGetValue(this, out var p)) {
      if (p == WorkProgress.Done) {
        Contract.Assert(this.ResolvedExpression != null);
      } else {
        // there is a cycle
        resolver.reporter.Error(MessageSource.Resolver, this,
          "default-valued expressions are cyclicly dependent; this is not allowed, since it would cause infinite expansion");
        // nevertheless, to avoid any issues in the resolver, fill in the .ResolvedExpression field with something
        this.ResolvedExpression = Expression.CreateBoolLiteral(this.Origin, false);
      }
      return;
    }
    Contract.Assert(this.ResolvedExpression == null);

    visited.Add(this, WorkProgress.BeingVisited);
    var typeMap = GetTypeMap();
    var s = new DefaultValueSubstituter(resolver, visited, this.receiver, this.substMap, typeMap, this.AtLabel);
    var body = s.Substitute(this.formal.DefaultValue!);
    this.ResolvedExpression = s.LetLHSs.Count == 0 ? body : new LetExpr(this.Origin, s.LetLHSs, s.LetRHSs, body, true) { Type = body.Type };
    visited[this] = WorkProgress.Done;
  }

  class DefaultValueSubstituter : Substituter {
    private ModuleResolver resolver;
    private Dictionary<DefaultValueExpression, DefaultValueExpression.WorkProgress> visited;
    private bool insideOld;
    // Actual parameters are evaluated in the state of the call, so those used inside an "old" are let-bound outside of it.
    public readonly List<CasePattern<BoundVar>> LetLHSs = [];
    public readonly List<Expression> LetRHSs = [];

    public DefaultValueSubstituter(ModuleResolver resolver, Dictionary<DefaultValueExpression, DefaultValueExpression.WorkProgress> visited,
      Expression? receiverReplacement, Dictionary<IVariable, Expression> substMap, Dictionary<TypeParameter, Type> typeMap, Label? oldHeapLabel)
      : base(receiverReplacement, new Dictionary<IVariable, Expression>(substMap), typeMap, oldHeapLabel) {
      this.resolver = resolver;
      this.visited = visited;
    }

    public override Expression Substitute(Expression expr) {
      if (expr is DefaultValueExpression dve) {
        dve.FillIn(resolver, visited);
        Contract.Assert(dve.ResolvedExpression != null); // postcondition of FillIn
      }
      var wasInsideOld = insideOld;
      insideOld |= expr is OldExpr;
      var result = base.Substitute(expr);
      insideOld = wasInsideOld;
      if (insideOld && expr is IdentifierExpr or ThisExpr && result.Resolved is not (IdentifierExpr or ThisExpr or LiteralExpr)) {
        var boundVar = new BoundVar(expr.Origin, "x", result.Type);
        var lhs = new CasePattern<BoundVar>(expr.Origin, boundVar);
        lhs.AssembleExpr(null);
        LetLHSs.Add(lhs);
        LetRHSs.Add(result);
        result = new IdentifierExpr(expr.Origin, boundVar);
        if (expr is IdentifierExpr identifierExpr) {
          substMap[identifierExpr.Var] = result;
        }
      }
      return result;
    }
  }
}

public class DefaultValueExpressionType : DefaultValueExpression, ICloneable<DefaultValueExpressionType> {
  private Dictionary<TypeParameter, Type> typeMap;

  public DefaultValueExpressionType(IOrigin origin, Formal formal,
    Expression? receiver, Dictionary<IVariable, Expression> substMap, Dictionary<TypeParameter, Type> typeMap)
    : base(origin, formal, receiver, substMap) {
    this.typeMap = typeMap;
  }

  public DefaultValueExpressionType(Cloner cloner, DefaultValueExpressionType original) : base(cloner, original) {
    typeMap = original.typeMap;
  }

  public DefaultValueExpressionType Clone(Cloner cloner) {
    return new DefaultValueExpressionType(cloner, this);
  }

  protected override Dictionary<TypeParameter, Type> GetTypeMap() {
    return typeMap;
  }
}

public class DefaultValueExpressionPreType : DefaultValueExpression, ICloneable<DefaultValueExpressionPreType> {
  private Dictionary<TypeParameter, PreType> preTypeMap;

  public DefaultValueExpressionPreType(IOrigin origin, Formal formal,
    Expression? receiver, Dictionary<IVariable, Expression> substMap, Dictionary<TypeParameter, PreType> preTypeMap)
    : base(origin, formal, receiver, substMap) {
    this.preTypeMap = preTypeMap;
  }

  public DefaultValueExpressionPreType(Cloner cloner, DefaultValueExpressionPreType original) : base(cloner, original) {
    preTypeMap = original.preTypeMap;
  }

  public DefaultValueExpressionPreType Clone(Cloner cloner) {
    return new DefaultValueExpressionPreType(cloner, this);
  }

  protected override Dictionary<TypeParameter, Type> GetTypeMap() {
    return preTypeMap.ToDictionary(
      x => x.Key,
      x => PreType2TypeUtil.PreType2FixedType(x.Value));
  }
}
