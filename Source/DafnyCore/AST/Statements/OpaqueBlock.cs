using System.Collections.Generic;
using System.Linq;
using Microsoft.Dafny.Auditor;

namespace Microsoft.Dafny;

public class OpaqueBlock : BlockStmt, ICanResolveNewAndOld, ICloneable<OpaqueBlock> {
  public List<AttributedExpression> Ensures;

  /**
   * Empty if the block has no modifies clause. Its frame is then the enclosing context's, though the verifier
   * forgets the whole heap after such a block (https://github.com/dafny-lang/dafny/issues/7017).
   */
  public Specification<FrameExpression> Modifies;

  /// <summary>
  /// False if the block was written without a body. A block with statements always has one.
  /// </summary>
  public bool HasBody { get; }

  /// <summary>
  /// True if the block has no body but ensures clauses, which are then assumed
  /// </summary>
  public bool IsAssumption => !HasBody && Ensures.Count != 0;

  protected OpaqueBlock(Cloner cloner, OpaqueBlock original) : base(cloner, original) {
    Ensures = original.Ensures.Select(cloner.CloneAttributedExpr).ToList();
    Modifies = cloner.CloneSpecFrameExpr(original.Modifies);
    HasBody = original.HasBody;
    if (cloner.CloneResolvedFields) {
      inGhostContext = original.inGhostContext;
    }
  }

  public override IEnumerable<Expression> SpecificationSubExpressions {
    get {
      foreach (var e in Ensures) {
        yield return e.E;
      }
      foreach (var e in Modifies.Expressions!) {
        yield return e.E;
      }
    }
  }

  [SyntaxConstructor]
  public OpaqueBlock(IOrigin origin, List<Statement> body,
    List<AttributedExpression> ensures,
    Specification<FrameExpression> modifies, List<Label> labels, Attributes? attributes = null, bool hasBody = true)
    : base(origin, body, labels, attributes) {
    Ensures = ensures;
    Modifies = modifies;
    HasBody = hasBody || body.Count != 0;
  }

  public override void GenResolve(INewOrOldResolver resolver, ResolutionContext resolutionContext) {
    if (!HasBody && !resolutionContext.IsGhost && resolver.Options.ForbidNondeterminism) {
      resolver.Reporter.Error(MessageSource.Resolver, GeneratorErrors.ErrorId.c_bodyless_opaque_block_forbidden, Origin,
        "opaque block without a body forbidden by the --enforce-determinism option");
    }

    resolver.Scope.PushMarker();
    foreach (Statement ss in Body) {
      resolver.ResolveStatementWithLabels(ss, resolutionContext);
    }
    resolver.Scope.PopMarker();

    resolver.ResolveAttributes(Modifies, resolutionContext);
    foreach (var fe in Modifies.Expressions!) {
      resolver.ResolveFrameExpression(fe, FrameExpressionUse.Modifies, resolutionContext);
    }

    foreach (var ensure in Ensures) {
      resolver.ResolveAttributes(ensure, resolutionContext);
      resolver.ResolveExpression(ensure.E, resolutionContext);
      resolver.ConstrainTypeExprBool(ensure.E, "Postcondition must be a boolean (got {0})");
    }
    base.GenResolve(resolver, resolutionContext);
  }

  private bool? inGhostContext;

  /// <summary>
  /// Whether the block is in a ghost context, where it may change only ghost fields. Unlike IsGhost, it does not depend
  /// on the block's statements, since what the code after the block may assume must not.
  /// </summary>
  public bool InGhostContext => inGhostContext == true;

  /// <summary>
  /// Whether the block's frame may include a non-ghost field: one in its modifies clause, or, if it has none, one in
  /// the enclosing context's frame, which is then its frame.
  /// </summary>
  public bool MayModifyNonGhostFields => Modifies.Expressions!.Count == 0 || Modifies.Expressions.Any(frame =>
    frame.Field == null ? frame.E is not SetDisplayExpr { Elements.Count: 0 } : !frame.Field.IsGhost);

  public override void ResolveGhostness(ModuleResolver resolver, ErrorReporter reporter, bool mustBeErasable,
    ICodeContext codeContext, string? proofContext,
    bool allowAssumptionVariables, bool inConstructorInitializationPhase) {
    // Kept from the first resolution: MatchFlattener resolves a flattened match again, as ghost if its cases all are
    inGhostContext ??= mustBeErasable;
    base.ResolveGhostness(resolver, reporter, mustBeErasable, codeContext, proofContext, allowAssumptionVariables,
      inConstructorInitializationPhase);
  }

  public new OpaqueBlock Clone(Cloner cloner) {
    return new OpaqueBlock(cloner, this);
  }

  /// <summary>
  /// What a block without a body may change besides the heap, as for a loop without a body: the mutable variables that
  /// its ensures clauses mention and, if the block comes before new;, the fields of this that they mention.
  /// </summary>
  public (List<IVariable> Variables, List<Field> Fields) BodylessFrame(DafnyOptions options, bool beforeNew) {
    var freeVariables = new HashSet<IVariable>();
    var usesHeap = false;
    foreach (var ensure in Ensures) {
      FreeVariablesUtil.ComputeFreeVariables(options, ensure.E, freeVariables, ref usesHeap);
    }
    List<Field> fields = beforeNew
      ? Ensures.SelectMany(ensure => ensure.E.DescendantsAndSelf).OfType<MemberSelectExpr>()
        .Where(select => select.Member is Field { IsStatic: false, IsInstanceIndependentConstant: false } &&
                         Expression.AsThis(select.Obj) != null)
        .Select(select => (Field)select.Member).Distinct().ToList()
      : [];
    return (freeVariables.Where(variable => variable.IsMutable).ToList(), fields);
  }

  public override IEnumerable<Assumption> Assumptions(Declaration decl) {
    if (IsAssumption) {
      yield return new Assumption(decl, Origin, AssumptionDescription.OpaqueBlockWithoutBody);
    }
  }
}