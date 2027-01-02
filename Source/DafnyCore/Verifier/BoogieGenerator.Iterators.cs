//-----------------------------------------------------------------------------
//
// Copyright (C) Microsoft Corporation.  All Rights Reserved.
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------
#nullable disable
using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Diagnostics.Contracts;
using System.IO;
using System.Reflection;
using System.Security.Cryptography;
using Bpl = Microsoft.Boogie;
using BplParser = Microsoft.Boogie.Parser;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading;
using Microsoft.Boogie;
using static Dafny.Util;
using Core;
using DafnyCore.Verifier;
using Microsoft.BaseTypes;
using Dafny.Compilers;
using Dafny.Triggers;
using Action = System.Action;
using PODesc = Dafny.ProofObligationDescription;
using static Dafny.GenericErrors;

namespace Dafny {
  public partial class BoogieGenerator {
    void AddIteratorSpecAndBody(IteratorDecl iter) {
      Contract.Requires(iter != null);
      Contract.Ensures(fuelContext == Contract.OldValue(fuelContext));

      FuelContext oldFuelContext = this.fuelContext;
      this.fuelContext = FuelSetting.NewFuelContext(iter);
      IsAllocContext = new IsAllocContext(options, false);

      // wellformedness check for method specification
      Bpl.Procedure proc = AddIteratorProc(iter, MethodTranslationKind.SpecWellformedness);
      sink.AddTopLevelDeclaration(proc);
      if (InVerificationScope(iter)) {
        AddIteratorWellformednessCheck(iter, proc);
      }
      // the method itself
      if (iter.Body != null && InVerificationScope(iter)) {
        proc = AddIteratorProc(iter, MethodTranslationKind.Implementation);
        sink.AddTopLevelDeclaration(proc);
        // ...and its implementation
        AddIteratorImpl(iter, proc);
      }
      this.fuelContext = oldFuelContext;
      IsAllocContext = null;
    }


    Bpl.Procedure AddIteratorProc(IteratorDecl iter, MethodTranslationKind kind) {
      Contract.Requires(iter != null);
      Contract.Requires(kind == MethodTranslationKind.SpecWellformedness || kind == MethodTranslationKind.Implementation);
      Contract.Requires(Predef != null);
      Contract.Requires(currentModule == null && codeContext == null);
      Contract.Ensures(currentModule == null && codeContext == null);
      Contract.Ensures(Contract.Result<Bpl.Procedure>() != null);

      proofDependencies.SetCurrentDefinition(MethodVerboseName(iter.FullDafnyName, kind), iter);
      currentModule = iter.EnclosingModuleDefinition;
      codeContext = iter;

      var etran = new ExpressionTranslator(this, Predef, iter.Origin, iter);

      var inParams = new List<Bpl.Variable>();
      GenerateMethodParametersChoose(iter.Origin, iter, kind,
        true, true, false, etran, inParams, out var outParams);

      var req = new List<Bpl.Requires>();
      var mod = new List<Bpl.IdentifierExpr>();
      var ens = new List<Bpl.Ensures>();
      // FREE PRECONDITIONS
      mod.Add(etran.HeapCastToIdentifierExpr);

      if (kind != MethodTranslationKind.SpecWellformedness) {
        // USER-DEFINED SPECIFICATIONS
        var comment = "user-defined preconditions";
        foreach (var p in iter.Requires) {
          req.Add(FreeRequires(p.E.Origin, etran.CanCallAssumption(p.E), comment, true));
          var (errorMessage, successMessage) = CustomErrorMessage(p.Attributes);
          if (p.Label != null && kind == MethodTranslationKind.Implementation) {
            // don't include this precondition here, but record it for later use
            p.Label.E = etran.Old.TrExpr(p.E);
          } else {
            foreach (var split in TrSplitExprForMethodSpec(new BodyTranslationContext(false), p.E, etran, kind)) {
              if (kind == MethodTranslationKind.Call && split.Tok.IsInherited(currentModule)) {
                // this precondition was inherited into this module, so just ignore it
              } else {
                req.Add(Requires(split.Tok, split.IsOnlyFree, p.E, split.E, errorMessage, successMessage, comment));
                comment = null;
                // the free here is not linked to the free on the original expression (this is free things generated in the splitting.)
              }
            }
          }
        }
        // Clients get the ensures clauses from MoveNext, so "old" in them refers to the heap on entry to that call
        var oldIterHeap = new Bpl.IdentifierExpr(iter.Origin, "$_OldIterHeap", Predef.HeapType);
        var wh = BplAnd(
          FunctionCall(iter.Origin, BuiltinFunction.IsGoodHeap, null, oldIterHeap),
          HeapSucc(oldIterHeap, etran.HeapExpr));
        outParams.GetOrAdd(new Bpl.Formal(iter.Origin, new Bpl.TypedIdent(iter.Origin, "$_OldIterHeap", Predef.HeapType, wh), false));
        var ensEtran = new ExpressionTranslator(this, Predef, etran.HeapExpr, oldIterHeap, iter);
        outParams.GetOrAdd(new Bpl.Formal(iter.Origin,
          new Bpl.TypedIdent(iter.Origin, FinishedIterHeap(iter.Origin).Name, Predef.HeapType), false));
        comment = "user-defined postconditions";
        foreach (var p in iter.Ensures) {
          var clauseEtran = MayDependOnIteratorValidity(p.E)
            ? new ExpressionTranslator(ensEtran, FinishedIterHeap(iter.Origin))
            : ensEtran;
          var canCalls = clauseEtran.CanCallAssumption(p.E);
          AddEnsures(ens, FreeEnsures(p.E.Origin, canCalls, comment, true));

          foreach (var split in TrSplitExprForMethodSpec(new BodyTranslationContext(false), p.E, clauseEtran, kind)) {
            if (kind == MethodTranslationKind.Implementation && split.Tok.IsInherited(currentModule) && !iter.MustReverify) {
              // this postcondition was inherited into this module, so just ignore it
            } else {
              AddEnsures(ens, Ensures(split.Tok, split.IsOnlyFree, p.E, split.E, null, null, comment));
              comment = null;
            }
          }
        }
        foreach (BoilerplateTriple tri in GetTwoStateBoilerplate(iter.Origin, iter.Modifies.Expressions, false, iter.AllowsAllocation, etran.Old, etran, etran.Old)) {
          ens.Add(Ensures(tri.tok, tri.IsFree, null, tri.Expr, tri.ErrorMessage, tri.SuccessMessage, tri.Comment));
        }
      }

      var name = MethodName(iter, kind);
      var proc = new Bpl.Procedure(iter.Origin, name, [],
        inParams, outParams.Values.ToList(), false, req, preserves: [], ens, measureCmds: [], mod, etran.TrAttributes(iter.Attributes, null));
      AddVerboseNameAttribute(proc, iter.FullDafnyName, kind);

      currentModule = null;
      codeContext = null;

      return proc;
    }

    void AddIteratorWellformednessCheck(IteratorDecl iter, Procedure proc) {
      Contract.Requires(iter != null);
      Contract.Requires(proc != null);
      Contract.Requires(currentModule == null && codeContext == null);
      Contract.Ensures(currentModule == null && codeContext == null);

      proofDependencies.SetCurrentDefinition(proc.VerboseName, iter);
      currentModule = iter.EnclosingModuleDefinition;
      codeContext = iter;

      List<Variable> inParams = Bpl.Formal.StripWhereClauses(proc.InParams);
      Contract.Assert(1 <= inParams.Count);  // there should at least be a receiver parameter
      Contract.Assert(proc.OutParams.Count == 0);

      var builder = new BoogieStmtListBuilder(this, options, new BodyTranslationContext(false));
      var etran = new ExpressionTranslator(this, Predef, iter.Origin, iter);
      // Don't do reads checks since iterator reads clauses mean something else.
      // See comment inside GenerateIteratorImplPrelude().
      etran = etran.WithReadsFrame(null);
      var localVariables = new Variables();
      GenerateIteratorImplPrelude(iter, inParams, [], builder, localVariables, etran);

      // check well-formedness of any default-value expressions (before assuming preconditions)
      foreach (var formal in iter.Ins.Where(formal => formal.DefaultValue != null)) {
        var e = formal.DefaultValue;
        CheckWellformed(e, new WFOptions(null, false, false, true), localVariables, builder, etran.WithReadsFrame(etran.readsFrame, null));
        builder.Add(new Bpl.AssumeCmd(e.Origin, etran.CanCallAssumption(e)));
        CheckSubrange(e.Origin, etran.TrExpr(e), e.Type, formal.Type, e, builder);
      }
      // check well-formedness of the preconditions, and then assume each one of them
      var wfOptions = new WFOptions();
      foreach (var p in iter.Requires) {
        CheckWellformedAndAssume(p.E, wfOptions, localVariables, builder, etran, "iterator requires clause");
      }
      // check well-formedness of the modifies and reads clauses
      CheckFrameWellFormed(wfOptions, iter.Modifies.Expressions, localVariables, builder, etran);
      CheckFrameWellFormed(wfOptions, iter.Reads.Expressions, localVariables, builder, etran);
      // check well-formedness of the decreases clauses
      foreach (var p in iter.Decreases.Expressions) {
        CheckWellformed(p, wfOptions, localVariables, builder, etran);
      }

      // Next, we assume about this.* whatever we said that the iterator constructor promises
      foreach (var p in ConjunctsOf(iter.Member_Init.Ens)) {
        builder.Add(TrAssumeCmdWithDependencies(etran, p.E.Origin, p.E, "iterator ensures clause"));
      }

      // play havoc with the heap, except at the locations prescribed by (this._reads - this._modifies - {this})
      var th = new ThisExpr(iter);  // resolve here
      var rds = new MemberSelectExpr(iter.Origin, th, iter.Member_Reads);
      var mod = new MemberSelectExpr(iter.Origin, th, iter.Member_Modifies);
      builder.Add(Call(builder.Context, iter.Origin, "$IterHavoc0",
        [etran.TrExpr(th), etran.TrExpr(rds), etran.TrExpr(mod)],
        []));

      // assume the automatic yield-requires precondition (which is always well-formed):  this.Valid()
      var validCall = new FunctionCallExpr(iter.Origin, new Name("Valid"), th, iter.Origin, Token.NoToken, new List<Expression>());
      validCall.Function = iter.Member_Valid;  // resolve here
      validCall.Type = Type.Bool;  // resolve here
      validCall.TypeApplication_AtEnclosingClass = iter.TypeArgs.ConvertAll(tp => (Type)new UserDefinedType(tp));  // resolve here
      validCall.TypeApplication_JustFunction = []; // resolved here

      builder.Add(TrAssumeCmd(iter.Origin, etran.TrExpr(validCall)));

      // check well-formedness of the user-defined part of the yield-requires
      foreach (var p in iter.YieldRequires) {
        CheckWellformedAndAssume(p.E, new WFOptions(), localVariables, builder, etran, "iterator yield-requires clause");
      }

      // save the heap (representing the state where yield-requires holds):  $_OldIterHeap := Heap;
      var oldIterHeap = localVariables.GetOrAdd(new Bpl.LocalVariable(iter.Origin, new Bpl.TypedIdent(iter.Origin, "$_OldIterHeap", Predef.HeapType)));
      builder.Add(Bpl.Cmd.SimpleAssign(iter.Origin, new Bpl.IdentifierExpr(iter.Origin, oldIterHeap), etran.HeapExpr));
      // simulate a modifies this, this._modifies, this._new;
      var nw = new MemberSelectExpr(iter.Origin, th, iter.Member_New);
      builder.Add(Call(builder.Context, iter.Origin, "$IterHavoc1",
        [etran.TrExpr(th), etran.TrExpr(mod), etran.TrExpr(nw)],
        []));
      // assume the implicit postconditions promised by MoveNext:
      // assume fresh(_new - old(_new));
      var yeEtran = new ExpressionTranslator(this, Predef, etran.HeapExpr, new Bpl.IdentifierExpr(iter.Origin, "$_OldIterHeap", Predef.HeapType), iter);
      var old_nw = new OldExpr(iter.Origin, nw);
      old_nw.Type = nw.Type;  // resolve here
      var setDiff = new BinaryExpr(iter.Origin, BinaryExpr.Opcode.Sub, nw, old_nw);
      setDiff.ResolvedOp = BinaryExpr.ResolvedOpcode.SetDifference; setDiff.Type = nw.Type;  // resolve here
      Expression cond = new FreshExpr(iter.Origin, setDiff);
      cond.Type = Type.Bool;  // resolve here
      builder.Add(TrAssumeCmd(iter.Origin, yeEtran.TrExpr(cond)));

      // check wellformedness of postconditions
      var yeBuilder = new BoogieStmtListBuilder(this, options, builder.Context);
      var endBuilder = new BoogieStmtListBuilder(this, options, builder.Context);
      // In the yield-ensures case:  assume this.Valid();
      yeBuilder.Add(TrAssumeCmdWithDependencies(yeEtran, iter.Origin, validCall, "iterator validity"));
      Contract.Assert(iter.OutsFields.Count == iter.OutsHistoryFields.Count);
      for (int i = 0; i < iter.OutsFields.Count; i++) {
        var y = iter.OutsFields[i];
        var ys = iter.OutsHistoryFields[i];
        var thisY = new MemberSelectExpr(iter.Origin, th, y);
        var thisYs = new MemberSelectExpr(iter.Origin, th, ys);
        var oldThisYs = new OldExpr(iter.Origin, thisYs);
        oldThisYs.Type = thisYs.Type;  // resolve here
        var singleton = new SeqDisplayExpr(iter.Origin, [thisY]);
        singleton.Type = thisYs.Type;  // resolve here
        var concat = new BinaryExpr(iter.Origin, BinaryExpr.Opcode.Add, oldThisYs, singleton);
        concat.ResolvedOp = BinaryExpr.ResolvedOpcode.Concat; concat.Type = oldThisYs.Type;  // resolve here

        // In the yield-ensures case:  assume this.ys == old(this.ys) + [this.y];
        yeBuilder.Add(TrAssumeCmd(iter.Origin, Bpl.Expr.Eq(yeEtran.TrExpr(thisYs), yeEtran.TrExpr(concat))));
        // In the ensures case:  assume this.ys == old(this.ys);
        endBuilder.Add(TrAssumeCmd(iter.Origin, Bpl.Expr.Eq(yeEtran.TrExpr(thisYs), yeEtran.TrExpr(oldThisYs))));
      }

      foreach (var p in iter.YieldEnsures) {
        CheckWellformedAndAssume(p.E, wfOptions, localVariables, yeBuilder, yeEtran, "iterator yield-ensures clause");
      }
      foreach (var p in iter.Ensures) {
        CheckWellformedAndAssume(p.E, wfOptions, localVariables, endBuilder, yeEtran, "iterator ensures clause");
      }
      builder.Add(new Bpl.IfCmd(iter.Origin, null, yeBuilder.Collect(iter.Origin), null, endBuilder.Collect(iter.Origin)));

      Bpl.StmtList stmts = builder.Collect(iter.Origin);

      if (EmitImplementation(iter.Attributes)) {
        QKeyValue kv = etran.TrAttributes(iter.Attributes, null);
        AddImplementationWithAttributes(GetToken(iter), proc, inParams, [],
          localVariables, stmts, kv);
      }

      Reset();
    }

    void AddIteratorImpl(IteratorDecl iter, Bpl.Procedure proc) {
      Contract.Requires(iter != null);
      Contract.Requires(proc != null);
      Contract.Requires(sink != null && Predef != null);
      Contract.Requires(iter.Body != null);
      Contract.Requires(currentModule == null && codeContext == null && yieldCountVariable == null && _tmpIEs.Count == 0);
      Contract.Ensures(currentModule == null && codeContext == null && yieldCountVariable == null && _tmpIEs.Count == 0);

      proofDependencies.SetCurrentDefinition(proc.VerboseName, iter);
      currentModule = iter.EnclosingModuleDefinition;
      codeContext = iter;

      List<Variable> inParams = Bpl.Formal.StripWhereClauses(proc.InParams);
      Contract.Assert(1 <= inParams.Count);  // there should at least be a receiver parameter
      List<Variable> outParams = Bpl.Formal.StripWhereClauses(proc.OutParams);

      var builder = new BoogieStmtListBuilder(this, options, new BodyTranslationContext(iter.ContainsHide));
      var etran = new ExpressionTranslator(this, Predef, iter.Origin, iter);
      // Don't do reads checks since iterator reads clauses mean something else.
      // See comment inside GenerateIteratorImplPrelude().
      etran = etran.WithReadsFrame(null);
      var localVariables = new Variables();
      GenerateIteratorImplPrelude(iter, inParams, [], builder, localVariables, etran);

      // add locals for the yield-history variables and the extra variables
      // Assume the precondition and postconditions of the iterator constructor method
      foreach (var p in ConjunctsOf(iter.Member_Init.Req)) {
        if (p.Label != null) {
          // don't include this precondition here
          Contract.Assert(p.Label.E != null);  // it should already have been recorded
        } else {
          builder.Add(TrAssumeCmdWithDependencies(etran, p.E.Origin, p.E, "iterator constructor requires clause"));
        }
      }
      foreach (var p in ConjunctsOf(iter.Member_Init.Ens)) {
        // these postconditions are two-state predicates, but that's okay, because we haven't changed anything yet
        builder.Add(TrAssumeCmdWithDependencies(etran, p.E.Origin, p.E, "iterator constructor ensures clause"));
      }
      // add the _yieldCount variable, and assume its initial value to be 0
      yieldCountVariable = (Bpl.LocalVariable)localVariables.GetOrAdd(new Bpl.LocalVariable(iter.Origin,
        new Bpl.TypedIdent(iter.Origin, iter.YieldCountVariable.AssignUniqueName(CurrentDeclaration.IdGenerator), TrType(iter.YieldCountVariable.Type))));
      yieldCountVariable.TypedIdent.WhereExpr = YieldCountAssumption(iter, etran);  // by doing this after setting "yieldCountVariable", the variable can be used by YieldCountAssumption
      builder.Add(TrAssumeCmd(iter.Origin, Bpl.Expr.Eq(new Bpl.IdentifierExpr(iter.Origin, yieldCountVariable), Bpl.Expr.Literal(0))));
      // do an initial YieldHavoc
      YieldHavoc(iter.Origin, iter, builder, etran);

      // translate the body of the iterator
      TrStmtList([iter.Body], builder, localVariables, etran, null, processLabels: false);
      FinishIterator(iter, builder, etran);
      var stmts = builder.Collect(iter.Body.StartToken);

      if (EmitImplementation(iter.Attributes)) {
        // emit the impl only when there are proof obligations.
        QKeyValue kv = etran.TrAttributes(iter.Attributes, null);

        AddImplementationWithAttributes(GetToken(iter), proc, inParams,
          outParams, localVariables, stmts, kv);
      }

      yieldCountVariable = null;
      Reset();
    }

    private Bpl.IdentifierExpr FinishedIterHeap(IOrigin tok) => new(tok, "$_FinishedIterHeap", Predef.HeapType);

    /// <summary>
    /// Generate, at the end of the body of an iterator:
    ///   $_FinishedIterHeap := update($Heap, this, _finished, $Box(true));
    ///   assume $IsGoodHeap($_FinishedIterHeap);
    /// MoveNext must not be called on a finished iterator, but its caller may assume the "ensures" clauses, so these must
    /// not say that the iterator is still Valid(). Valid() has no definition and reads all fields of "this". Think of it
    /// as implying !this._finished, and of MoveNext as setting this._finished when it returns false. No program can name
    /// the field, so only a clause that says something about the validity of "this" can depend on it.
    /// </summary>
    private void FinishIterator(IteratorDecl iter, BoogieStmtListBuilder builder, ExpressionTranslator etran) {
      var tok = iter.Origin;
      // The field is not a member of the class, so nothing else declares it. Without the declaration, the axiom that tells
      // it from other fields would be pruned.
      var declared = fields.ContainsKey(iter.FinishedField);
      var field = GetField(iter.FinishedField);
      if (!declared) {
        sink.AddTopLevelDeclaration(field);
      }
      builder.Add(Bpl.Cmd.SimpleAssign(tok, FinishedIterHeap(tok),
        UpdateHeap(tok, etran.HeapExpr, new Bpl.IdentifierExpr(tok, etran.This, Predef.RefType),
          new Bpl.IdentifierExpr(tok, field), ApplyBox(tok, Bpl.Expr.True))));
      builder.Add(TrAssumeCmd(tok, FunctionCall(tok, BuiltinFunction.IsGoodHeap, null, FinishedIterHeap(tok))));
    }

    /// <summary>
    /// Returns false only if the value of "expression" is determined by the parts of the state that a program can name.
    /// All other state is what a function without a body may read, such as Valid() of an iterator. So the result is true if
    /// the expression or the body of a function it uses, directly or indirectly, uses such a function, applies a function
    /// value (which may be such a function), or compares all fields of an object. Bodies are used even if they are opaque
    /// or not exported: they determine the value, whether or not the verifier may use them.
    ///
    /// Other clauses are checked in the final state of the body, although their value is the same in the state of
    /// FinishIterator: the verifier often can't show this for a function that may read "this" by way of a set of objects.
    /// </summary>
    private static bool MayDependOnIteratorValidity(Expression expression) {
      var visited = new HashSet<Function>();
      var todo = new Stack<Expression>();
      todo.Push(expression);
      while (todo.TryPop(out var root)) {
        foreach (var e in root.DescendantsAndSelf) {
          switch (e) {
            case ApplyExpr or UnchangedExpr:
              return true;
            case SeqConstructionExpr { Initializer: var initializer } when initializer.Resolved is not LambdaExpr:
              return true;
          }
          // A function that is selected but not applied is not used: the value of the selection is the same in all states.
          if (e is not FunctionCallExpr { Function: var function }) {
            continue;
          }
          if (!function.ReadsHeap) {
            continue; // the state is not an argument of the function
          }
          if (function.Body == null) {
            return true;
          }
          if (visited.Add(function)) {
            todo.Push(function.Body);
          }
        }
      }
      return false;
    }

    Bpl.Expr YieldCountAssumption(IteratorDecl iter, ExpressionTranslator etran) {
      Contract.Requires(iter != null);
      Contract.Requires(etran != null);
      Contract.Requires(yieldCountVariable != null);
      Bpl.Expr wh = Bpl.Expr.True;
      foreach (var ys in iter.OutsHistoryFields) {
        // add the conjunct:  _yieldCount == |this.ys|
        wh = BplAnd(wh, Bpl.Expr.Eq(new Bpl.IdentifierExpr(iter.Origin, yieldCountVariable),
          FunctionCall(iter.Origin, BuiltinFunction.SeqLength, null,
            ApplyUnbox(iter.Origin, ReadHeap(iter.Origin, etran.HeapExpr,
              new Bpl.IdentifierExpr(iter.Origin, etran.This, Predef.RefType),
              new Bpl.IdentifierExpr(iter.Origin, GetField(ys))), TrType(ys.Type)))));
      }
      return wh;
    }

    void GenerateIteratorImplPrelude(IteratorDecl iter, List<Variable> inParams, List<Variable> outParams,
      BoogieStmtListBuilder builder, Variables localVariables, ExpressionTranslator etran) {
      Contract.Requires(iter != null);
      Contract.Requires(inParams != null);
      Contract.Requires(outParams != null);
      Contract.Requires(builder != null);
      Contract.Requires(localVariables != null);
      Contract.Requires(Predef != null);

      // set up the information used to verify the method's modifies clause
      var iteratorFrame = new List<FrameExpression>();
      var th = new ThisExpr(iter);
      iteratorFrame.Add(new FrameExpression(iter.Origin, th, null));
      iteratorFrame.AddRange(iter.Modifies.Expressions);
      // Note we explicitly do NOT use iter.Reads, because reads clauses on iterators
      // mean something different from reads clauses on functions or methods:
      // the memory locations that are not havoced by a yield statement.
      // Look for the references to the YieldHavoc, IterHavoc0 and IterHavoc1 DafnyPrelude.bpl functions for details.
      Contract.Assert(etran.readsFrame == null);
      DefineFrame(iter.Origin, etran.ModifiesFrame(iter.Origin), iteratorFrame, builder, localVariables, null);
      builder.AddCaptureState(iter.Origin, false, "initial state");
    }

    /// <summary>
    /// Generate:
    ///   havoc Heap \ {this} \ _reads \ _new;
    ///   assume this.Valid();
    ///   assume YieldRequires;
    ///   $_OldIterHeap := Heap;
    /// </summary>
    void YieldHavoc(IOrigin tok, IteratorDecl iter, BoogieStmtListBuilder builder, ExpressionTranslator etran) {
      Contract.Requires(tok != null);
      Contract.Requires(iter != null);
      Contract.Requires(builder != null);
      Contract.Requires(etran != null);
      // havoc Heap \ {this} \ _reads \ _new;
      var th = new ThisExpr(iter);
      var rds = new MemberSelectExpr(tok, th, iter.Member_Reads);
      var nw = new MemberSelectExpr(tok, th, iter.Member_New);
      builder.Add(Call(builder.Context, tok, "$YieldHavoc",
        [etran.TrExpr(th), etran.TrExpr(rds), etran.TrExpr(nw)],
        []));
      // assume YieldRequires;
      foreach (var p in iter.YieldRequires) {
        builder.Add(TrAssumeCmdWithDependencies(etran, tok, p.E, "iterator yield-requires clause"));
      }
      // $_OldIterHeap := Heap;
      builder.Add(Bpl.Cmd.SimpleAssign(tok, new Bpl.IdentifierExpr(tok, "$_OldIterHeap", Predef.HeapType), etran.HeapExpr));
    }

    /// <summary>
    /// An iterator body changes some heap locations without a check against the enclosing modifies clause: allocation
    /// adds to this._new, and a yield adds to the history fields and lets the client change every object other than
    /// "this" and those in this._reads and this._new. A frame condition assumed after a loop or an opaque block must
    /// allow for these changes.
    /// Returns null outside an iterator. Otherwise, "MayChange" says whether these changes may include the location
    /// (o, f), allocated before "statement" (a null "f" stands for any field of "o"), and "StillKnown" what they keep
    /// of this._new unless it is in "inFrame", the frame of "statement": it only grows, by allocation.
    ///
    /// "etranPre" and "etran" denote the states before and after "statement" (for a loop, at the loop head). So if
    /// (this, _new) is not in "inFrame", an object allocated before "statement" that is in _new in "etran" has been in
    /// _new throughout, and every yield has preserved it.
    /// </summary>
    (Func<Bpl.Expr, Bpl.Expr, Bpl.Expr> MayChange, Bpl.Expr StillKnown)? UncheckedIteratorChanges(Statement statement,
      ExpressionTranslator etranPre, ExpressionTranslator etran, Func<Bpl.Expr, Bpl.Expr, Bpl.Expr> inFrame) {
      if (codeContext is not IteratorDecl iter) {
        return null;
      }
      var yields = ContainsYield(statement);
      var tok = statement.Origin;
      var th = new ThisExpr(iter);
      Bpl.Expr InFrame(Field field) => inFrame(etran.TrExpr(th), new Bpl.IdentifierExpr(tok, GetField(field)));
      Bpl.Expr In(ExpressionTranslator et, Field set, Bpl.Expr o) => FunctionCall(tok, BuiltinFunction.SetIsMember, null,
        et.TrExpr(new MemberSelectExpr(tok, th, set)), ApplyBox(tok, o));

      var updatedFields = new List<Field> { iter.Member_New };
      if (yields) {
        updatedFields.AddRange(iter.OutsHistoryFields);
      }
      Bpl.Expr MayChange(Bpl.Expr o, Bpl.Expr f) {
        var isThis = Bpl.Expr.Eq(o, etran.TrExpr(th));
        var changed = f == null ? isThis : BplAnd(isThis,
          updatedFields.Select(field => (Bpl.Expr)Bpl.Expr.Eq(f, new Bpl.IdentifierExpr(tok, GetField(field)))).Aggregate(BplOr));
        if (yields) {
          var preserved = BplOr(isThis, In(etran, iter.Member_Reads, o));
          preserved = BplOr(preserved, BplAnd(Bpl.Expr.Not(InFrame(iter.Member_New)), In(etran, iter.Member_New, o)));
          changed = BplOr(changed, Bpl.Expr.Not(preserved));
        }
        return changed;
      }

      var oVar = new Bpl.BoundVariable(tok, new Bpl.TypedIdent(tok, "$o", Predef.RefType));
      var bound = new Bpl.IdentifierExpr(tok, oVar);
      var before = In(etranPre, iter.Member_New, bound);
      var after = In(etran, iter.Member_New, bound);
      var trigger = new Bpl.Trigger(tok, true, [after], new Bpl.Trigger(tok, true, [before]));
      var newlyAllocated = BplAnd(Bpl.Expr.Neq(bound, Predef.Null), Bpl.Expr.Not(etranPre.IsAlloced(tok, bound)));
      var body = BplAnd(BplImp(before, after), BplImp(after, BplOr(before, newlyAllocated)));
      var stillKnown = BplOr(InFrame(iter.Member_New), new Bpl.ForallExpr(tok, [], [oVar], null, trigger, body));
      return (MayChange, stillKnown);
    }

    /// <summary>
    /// After an opaque block with a yield in it, forgets how many yields there were and the state at the start of the
    /// last call to MoveNext. The yield count is increased rather than havocked: a havoc would assume its where clause,
    /// _yieldCount == |ys|, which a modify statement in the block need not have kept.
    /// </summary>
    public void ForgetYieldState(Statement block, BoogieStmtListBuilder builder, Variables locals) {
      if (codeContext is not IteratorDecl || !ContainsYield(block)) {
        return;
      }
      var tok = block.Origin;
      var yieldCount = new Bpl.IdentifierExpr(tok, yieldCountVariable);
      var yields = new Bpl.IdentifierExpr(tok, locals.GetOrAdd(new Bpl.LocalVariable(tok,
        new Bpl.TypedIdent(tok, CurrentIdGenerator.FreshId("$yields_in_opaque#"), yieldCountVariable.TypedIdent.Type))));
      builder.Add(new Bpl.HavocCmd(tok, [yields, new Bpl.IdentifierExpr(tok, "$_OldIterHeap", Predef.HeapType)]));
      builder.Add(TrAssumeCmd(tok, Bpl.Expr.Le(Bpl.Expr.Literal(0), yields)));
      builder.Add(Bpl.Cmd.SimpleAssign(tok, yieldCount, Bpl.Expr.Binary(tok, Bpl.BinaryOperator.Opcode.Add, yieldCount, yields)));
    }

    static bool ContainsYield(Statement statement) => statement.DescendantsAndSelf.OfType<YieldStmt>().Any();
  }
}
