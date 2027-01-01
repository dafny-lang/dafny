using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;
using static Dafny.ResolutionErrors;

namespace Dafny;

public class Abstemious {
  private readonly ErrorReporter reporter;

  public Abstemious(ErrorReporter reporter) {
    this.reporter = reporter;
  }

  public void Check(Function fn) {
    if (fn.Body != null) {
      var abstemious = true;
      if (Attributes.ContainsBool(fn.Attributes, "abstemious", ref abstemious) && abstemious) {
        if (CoCallResolution.GuaranteedCoCtors(fn) == 0) {
          reporter.Error(MessageSource.Resolver, ErrorId.r_abstemious_needs_conconstructor, fn, "the value returned by an abstemious function must come from invoking a co-constructor");
        } else {
          CheckDestructsAreAbstemiousCompliant(fn.Body);
        }
      }
    }
  }

  private void CheckDestructsAreAbstemiousCompliant(Expression expr) {
    expr = expr.Resolved;
    if (expr is MemberSelectExpr) {
      var e = (MemberSelectExpr)expr;
      if (e.Member.EnclosingClass is CoDatatypeDecl) {
        var ide = Expression.StripParens(e.Obj).Resolved as IdentifierExpr;
        if (ide != null && ide.Var is Formal) {
          // cool
        } else {
          reporter.Error(MessageSource.Resolver, ErrorId.r_bad_astemious_destructor, expr, "an abstemious function is allowed to invoke a codatatype destructor only on its parameters");
        }
        return;
      }
    } else if (expr is NestedMatchExpr nestedMatchExpr) {
      if (nestedMatchExpr.Source.Type.IsCoDatatype) {
        var ide = Expression.StripParens(nestedMatchExpr.Source).Resolved as IdentifierExpr;
        if (ide != null && ide.Var is Formal) {
          // cool; fall through to check match branches
        } else {
          reporter.Error(MessageSource.Resolver, ErrorId.r_bad_astemious_nested_match, nestedMatchExpr.Source, "an abstemious function is allowed to codatatype-match only on its parameters");
          return;
        }
      }
    } else if (expr is MatchExpr) {
      var e = (MatchExpr)expr;
      if (e.Source.Type.IsCoDatatype) {
        var ide = Expression.StripParens(e.Source).Resolved as IdentifierExpr;
        if (ide != null && ide.Var is Formal) {
          // cool; fall through to check match branches
        } else {
          reporter.Error(MessageSource.Resolver, ErrorId.r_bad_astemious_match, e.Source, "an abstemious function is allowed to codatatype-match only on its parameters");
          return;
        }
      }
    } else if (ComparesCodatatypes(expr)) {
      reporter.Error(MessageSource.Resolver, ErrorId.r_bad_astemious_codatatype_equality, expr, "an abstemious function is not allowed to check codatatype equality");
      return;
    } else if (expr is StmtExpr) {
      var e = (StmtExpr)expr;
      // ignore the statement part
      CheckDestructsAreAbstemiousCompliant(e.E);
      return;
    }
    expr.SubExpressions.ForEach(CheckDestructsAreAbstemiousCompliant);
  }

  /// <summary>
  /// Returns whether evaluating "expr" itself, not its subexpressions, compares values that contain a codatatype value.
  /// </summary>
  private static bool ComparesCodatatypes(Expression expr) {
    return expr switch {
      BinaryExpr { ResolvedOp: not BinaryExpr.ResolvedOpcode.Concat } e => ContainsCodatatype(e.E0.Type, []),
      TernaryExpr { Op: TernaryExpr.Opcode.PrefixEqOp or TernaryExpr.Opcode.PrefixNeqOp } => true,
      SetDisplayExpr { Elements.Count: > 1 } e => ContainsCodatatype(e.Elements[0].Type, []),
      MapDisplayExpr { Elements.Count: > 1 } e => ContainsCodatatype(e.Elements[0].A.Type, []),
      SeqSelectExpr { SelectOne: true, E0: { } index } => ContainsCodatatype(index.Type, []),
      SeqUpdateExpr e => ContainsCodatatype(e.Index.Type, []),
      SetComprehension { TermIsSimple: false } e => ContainsCodatatype(e.Term.Type, []),
      MapComprehension { TermLeft: { } key } => ContainsCodatatype(key.Type, []),
      _ => false
    };
  }

  private static bool ContainsCodatatype(Type type, HashSet<DatatypeDecl> visited) {
    type = type.NormalizeToAncestorType();
    return type.IsCoDatatype || type.TypeArgs.Any(arg => ContainsCodatatype(arg, visited)) ||
           type.AsDatatype is { } datatype && visited.Add(datatype) &&
           datatype.Ctors.Any(ctor => ctor.Formals.Any(formal => ContainsCodatatype(formal.Type, visited)));
  }
}