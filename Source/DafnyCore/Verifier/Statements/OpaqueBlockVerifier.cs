#nullable disable
using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;
using DafnyIdentifierExpr = Dafny.IdentifierExpr;
using BoogieIdentifierExpr = Microsoft.Boogie.IdentifierExpr;

namespace Dafny;

using Boogie = Microsoft.Boogie;

public static class OpaqueBlockVerifier {
  public static void EmitBoogie(BoogieGenerator generator, OpaqueBlock block, BoogieStmtListBuilder builder,
    Variables locals, BoogieGenerator.ExpressionTranslator etran, IMethodCodeContext codeContext) {

    generator.CheckFrameWellFormed(generator.StatementWFOptions(etran), block.Modifies.Expressions, locals, builder, etran);
    if (block.Modifies.Expressions.Any()) {
      // Before the body, which can change what the clause denotes or exit the block early
      var desc = new ModifyFrameSubset("opaque block", block.Modifies.Expressions, codeContext.Modifies.Expressions);
      generator.CheckFrameSubset(block.Origin, block.Modifies.Expressions, null, null, etran, etran.ModifiesFrame(block.Origin),
        builder, desc, null);
    }

    var blockBuilder = new BoogieStmtListBuilder(generator, builder.Options, builder.Context);

    var bodyTranslator = GetBodyTranslator(generator, block, locals, etran, blockBuilder);
    var prevDefiniteAssignmentTrackers = generator.DefiniteAssignmentTrackers;
    var surrogateCount = generator.AssignedSurrogates.Count;
    generator.TrStmtList(block.Body, blockBuilder, locals, bodyTranslator, block.EntireRange);
    generator.DefiniteAssignmentTrackers = prevDefiniteAssignmentTrackers;

    var bodylessFrame = block.HasBody ? default : block.BodylessFrame(builder.Options, generator.InBodyInitContext);
    var assignedVariables = block.HasBody
      ? block.DescendantsAndSelf.SelectMany(s => s.GetAssignedLocals()).Select(ie => ie.Var).ToHashSet()
      : bodylessFrame.Variables.ToHashSet();
    List<AttributedExpression> totalEnsures = [];

    var variablesUsedInEnsures = block.Ensures.SelectMany(ae => ae.E.DescendantsAndSelf).
      OfType<DafnyIdentifierExpr>().DistinctBy(ie => ie.Var);
    var implicitAssignedIdentifiers =
      variablesUsedInEnsures.Where(v => assignedVariables.Contains(v.Var) && generator.DefiniteAssignmentTrackers.ContainsKey(v.Var.UniqueName));
    foreach (var v in implicitAssignedIdentifiers) {
      var expression = new AttributedExpression(Expression.CreateAssigned(v.Origin, v));
      totalEnsures.Add(expression);
      if (block.HasBody) {
        blockBuilder.Add(generator.Assert(
          v.Origin, etran.TrExpr(expression.E),
          new DefiniteAssignment("variable", v.Var.Name, "here"), builder.Context));
      }
    }

    foreach (var ensure in block.Ensures) {
      totalEnsures.Add(ensure);
      if (block.HasBody) {
        blockBuilder.Add(generator.Assert(
          ensure.Origin, etran.TrExpr(ensure.E),
          new OpaqueEnsuresDescription(), builder.Context,
          etran.TrAttributes(ensure.Attributes, null)));
      }
    }

    BoogieGenerator.ExpressionTranslator beforeBlockExpressionTranslator;
    if (block.Modifies.Expressions.Any()) {
      var uniqueId = generator.CurrentIdGenerator.FreshId("$Heap_before_opaque");
      var heapAtVariable = locals.GetOrAdd(new Boogie.LocalVariable(block.Origin,
        new TypedIdent(block.Origin, uniqueId, generator.Predef.HeapType)));
      builder.Add(Cmd.SimpleAssign(block.Origin, new Boogie.IdentifierExpr(block.Origin, heapAtVariable), etran.HeapExpr));

      beforeBlockExpressionTranslator = etran.WithHeapVariable(uniqueId);
    } else {
      beforeBlockExpressionTranslator = etran;
    }

    generator.PathAsideBlock(block.Origin, blockBuilder, builder);

    generator.ApplyModifiesEffect(block, beforeBlockExpressionTranslator, etran, builder, block.Modifies, true, block.InGhostContext);
    var havocTargets = assignedVariables.Select(v => new BoogieIdentifierExpr(v.Origin, v.UniqueName)).ToList();
    havocTargets.AddRange(block.HasBody
      ? generator.AssignedSurrogates.Skip(surrogateCount).DistinctBy(surrogate => surrogate.Name)
      : bodylessFrame.Fields.Select(generator.Surrogate));
    builder.Add(new HavocCmd(Token.NoToken, havocTargets));

    foreach (var ensure in totalEnsures) {
      generator.CheckWellformedAndAssume(ensure.E, new WFOptions(null, false),
        locals, builder, etran, null);
    }
    generator.ForgetYieldState(block, builder, locals);
  }

  private static BoogieGenerator.ExpressionTranslator GetBodyTranslator(BoogieGenerator generator, OpaqueBlock block, Variables locals,
    BoogieGenerator.ExpressionTranslator etran, BoogieStmtListBuilder blockBuilder) {
    BoogieGenerator.ExpressionTranslator bodyTranslator;
    if (block.Modifies.Expressions.Any()) {
      string modifyFrameName = BoogieGenerator.FrameVariablePrefix + generator.CurrentIdGenerator.FreshId("opaque#");
      generator.DefineFrame(block.Origin, etran.ModifiesFrame(block.Origin), block.Modifies.Expressions, blockBuilder, locals, modifyFrameName);
      bodyTranslator = etran.WithModifiesFrame(modifyFrameName);
    } else {
      bodyTranslator = etran;
    }

    return bodyTranslator;
  }

  class OpaqueEnsuresDescription : ProofObligationDescription {
    public override string SuccessDescription => "ensures always holds";

    public override string FailureDescription => "ensures could not be proved";

    public override string ShortDescription => "opaque block ensure clause";
    public override bool IsImplicit => false;
  }
}
