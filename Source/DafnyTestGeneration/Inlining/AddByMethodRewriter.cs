// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using System;
using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;
using Microsoft.Dafny;
using Program = Microsoft.Dafny.Program;
using Function = Microsoft.Dafny.Function;

namespace DafnyTestGeneration.Inlining;

/// <summary> Turns each compiled function that the predicate selects into a function-by-method. </summary>
public class AddByMethodRewriter : IRewriter {

  // determines whether byMethod body should be added to a function
  private readonly Func<MemberDecl, bool> shouldProcessPredicate;

  protected internal AddByMethodRewriter(ErrorReporter reporter, Func<MemberDecl, bool> shouldProcessPredicate)
    : base(reporter) {
    this.shouldProcessPredicate = shouldProcessPredicate;
  }

  internal void PreResolve(Program program) {
    AddByMethod(program.DefaultModule);
  }

  private void AddByMethod(TopLevelDecl d) {
    if (d is LiteralModuleDecl moduleDecl) {
      moduleDecl.ModuleDef.Children.OfType<TopLevelDecl>().ForEach(AddByMethod);
    } else if (d is TopLevelDeclWithMembers withMembers) {
      withMembers.Members.OfType<Function>().ForEach(AddByMethod);
    }
  }

  private void AddByMethod(Function func) {
    if (func.IsGhost ||
        func.Body == null ||
        func.ByMethodBody != null || !shouldProcessPredicate(func)) {
      return;
    }

    var returnStatement = new ReturnStmt(func.Body.Origin,
      [new ExprRhs(new Cloner().CloneExpr(func.Body))]);
    func.ByMethodBody = new BlockStmt(
      func.Body.Origin,
      [returnStatement]);
    func.ByMethodTok = func.Body.Origin;
  }
}