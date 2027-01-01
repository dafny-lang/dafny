using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;
using BoogieIdentifierExpr = Microsoft.Boogie.IdentifierExpr;

namespace Dafny;

using Boogie = Microsoft.Boogie;

public static class OpaqueBlockVerifier {
  public static void EmitBoogie(BoogieGenerator generator, OpaqueBlock block, BoogieStmtListBuilder builder,
    Variables locals, BoogieGenerator.ExpressionTranslator etran, IMethodCodeContext codeContext) {

    generator.CheckFrameWellFormed(generator.StatementWFOptions(etran), block.Modifies.Expressions, locals, builder, etran);
    if (block.Modifies.Expressions!.Any()) {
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

    var changedLocals = generator.ChangedLocals(block);
    if (block.HasBody) {
      foreach (var ensure in block.Ensures) {
        blockBuilder.Add(generator.Assert(
          ensure.Origin, etran.TrExpr(ensure.E),
          new OpaqueEnsuresDescription(), builder.Context,
          etran.TrAttributes(ensure.Attributes, null)));
      }

      // The block guarantees that its ensures clauses read the locals that it may change only where they are definitely
      // assigned: these definite-assignment checks hold at the end of the block, and the code after the block assumes
      // them. The other well-formedness checks, including the definite-assignment checks of the other locals, are
      // assumed here and made after the block, in states that include the one at the end of the block, so they cannot
      // make a definite-assignment check here hold vacuously without an error after the block.
      var definiteAssignmentChecks = blockBuilder.WithContext(blockBuilder.Context with {
        AssertMode = AssertMode.Assume,
        OpaqueBlockEnsures = new OpaqueBlockEnsuresCheck(changedLocals, blockBuilder.Context.AssertMode, AtEndOfBody: true)
      });
      foreach (var ensure in block.Ensures) {
        generator.CheckWellformed(ensure.E, new WFOptions(null, false), locals, definiteAssignmentChecks, etran);
      }
    } else {
      // Recorded like assignments, so that an enclosing opaque block forgets these fields too
      generator.AssignedSurrogates.AddRange(block.BodylessFrame(builder.Options, generator.InBodyInitContext).Fields
        .Select(generator.Surrogate));
    }

    BoogieGenerator.ExpressionTranslator beforeBlockExpressionTranslator;
    if (block.Modifies.Expressions!.Any()) {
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
    // Whether a local or field that the block may change is definitely assigned is unknown afterwards, except that one
    // that was definitely assigned before the block stays so: keeping the tracker's earlier value would let the assumed
    // definite-assignment checks constrain that value (dafny#6363, dafny#7027). The trackers are updated first, since
    // the where-clauses of the havocked variables mention them.
    var havocTargets = changedLocals.Select(v => new BoogieIdentifierExpr(v.Origin, v.UniqueName)).ToList();
    havocTargets.AddRange(generator.AssignedSurrogates.Skip(surrogateCount).DistinctBy(surrogate => surrogate.Name));
    foreach (var tracker in havocTargets.Select(target => generator.DefiniteAssignmentTrackers.GetValueOrDefault(target.Name))
               .Where(tracker => tracker != null)) {
      var assignedInBlock = locals.GetOrAdd(new Boogie.LocalVariable(block.Origin,
        new TypedIdent(block.Origin, generator.CurrentIdGenerator.FreshId("$assigned_in_opaque#"), Boogie.Type.Bool)));
      var assignedInBlockExpr = new BoogieIdentifierExpr(block.Origin, assignedInBlock);
      builder.Add(new HavocCmd(block.Origin, [assignedInBlockExpr]));
      builder.Add(Cmd.SimpleAssign(block.Origin, tracker, Boogie.Expr.Or(tracker, assignedInBlockExpr)));
    }
    builder.Add(new HavocCmd(Token.NoToken, havocTargets));

    // After the block, the definite-assignment checks of the ensures clauses for the locals that the block may change
    // are assumed and their other well-formedness checks are made; then the clauses are assumed.
    var afterBlock = builder.WithContext(builder.Context with {
      OpaqueBlockEnsures = new OpaqueBlockEnsuresCheck(changedLocals, AssertMode.Assume, AtEndOfBody: false)
    });
    foreach (var ensure in block.Ensures) {
      generator.CheckWellformed(ensure.E, new WFOptions(null, false), locals, afterBlock, etran);
      builder.Add(generator.TrAssumeCmdWithDependenciesAndExtend(etran, ensure.E.Origin, ensure.E, e => e));
    }
    generator.ForgetYieldState(block, builder, locals);
  }

  private static BoogieGenerator.ExpressionTranslator GetBodyTranslator(BoogieGenerator generator, OpaqueBlock block, Variables locals,
    BoogieGenerator.ExpressionTranslator etran, BoogieStmtListBuilder blockBuilder) {
    BoogieGenerator.ExpressionTranslator bodyTranslator;
    if (block.Modifies.Expressions!.Any()) {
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
