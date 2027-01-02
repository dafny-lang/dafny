using System.Collections.Generic;

namespace Dafny;

class AbstractSignatureCloner : ScopeCloner {

  private readonly List<(INode, INode)> clonedNames = [];
  private readonly Dictionary<ModuleDefinition, ModuleDefinition> clonedModules = [];

  public AbstractSignatureCloner(VisibilityScope? scope)
    : base(scope) {
  }

  public override ModuleDefinition CloneModuleDefinition(ModuleDefinition m, ModuleDefinition? newParent, Name name) {
    var basem = base.CloneModuleDefinition(m, newParent, name);
    basem.SourceDecls.RemoveAll(t => t is ModuleExportDecl);
    basem.ResolvedPrefixNamedModules.RemoveAll(t => t is ModuleExportDecl);
    return basem;
  }

  public override BlockStmt? CloneMethodBody(MethodOrConstructor m) {
    return null;
  }

  public override Expression CloneExpr(Expression expr) {
    var clone = base.CloneExpr(expr);
    if (expr is NameSegment or ExprDotName) {
      clonedNames.Add((expr, clone));
    }
    return clone;
  }

  public override ExtendedPattern CloneExtendedPattern(ExtendedPattern pat) {
    var clone = base.CloneExtendedPattern(pat);
    if (pat is IdPattern) {
      clonedNames.Add((pat, clone));
    }
    return clone;
  }

  /// <summary>
  /// The clones are resolved anew, without the declarations that are not exported. Report an error for each name that
  /// thereby refers to a different declaration, since the abstract import could promise something the module doesn't.
  /// </summary>
  public void ReportReboundNames(ModuleSignature original, ModuleSignature clone, ErrorReporter reporter) {
    AddClonedModules(original, clone);
    foreach (var (name, clonedName) in clonedNames) {
      var (referent, module) = GetReferent(name);
      var (clonedReferent, clonedModule) = GetReferent(clonedName);
      if (referent == null || clonedReferent == null) {
        continue; // for example, a name in a function body that is not exported
      }
      // Different abstract imports of the same module have the same origins, so compare the modules as well
      if (!referent.Equals(clonedReferent) ||
          (module != clonedModule && clonedModules.GetValueOrDefault(module!) != clonedModule)) {
        reporter.Error(MessageSource.Resolver, name,
          "module '{0}' cannot be imported abstractly, because '{1}' refers to a declaration that the import doesn't see by that name, " +
          "and would there refer to a different declaration", original.ModuleDef!.Name, name);
      }
    }
  }

  private void AddClonedModules(ModuleSignature original, ModuleSignature clone) {
    clonedModules[original.ModuleDef!] = clone.ModuleDef!;
    foreach (var (name, decl) in original.TopLevels) {
      if (decl is AbstractModuleDecl import && clone.TopLevels.GetValueOrDefault(name) is AbstractModuleDecl clonedImport) {
        AddClonedModules(import.Signature, clonedImport.Signature);
      }
    }
  }

  /// <summary>
  /// Returns the source range of the declaration (or the literal) that "name" refers to, and the declaration's module.
  /// </summary>
  private static (object?, ModuleDefinition?) GetReferent(INode name) {
    return name switch {
      IdPattern { ResolvedLit: { } literal } => (literal.ToString(), null),
      IdPattern pattern => (pattern.BoundVar?.Origin.ReportingRange, null),
      _ => ((Expression)name).Resolved switch {
        IdentifierExpr e => (e.Var.Origin.ReportingRange, null),
        MemberSelectExpr e => (e.Member.Origin.ReportingRange, e.Member.EnclosingClass.EnclosingModuleDefinition),
        DatatypeValue e => (e.Ctor!.Origin.ReportingRange, e.Ctor.EnclosingDatatype!.EnclosingModuleDefinition),
        // A module can have several names; what matters is what the names qualified by it refer to
        ResolverIdentifierExpr { Decl: not ModuleDecl } e => (e.Decl.Origin.ReportingRange, e.Decl.EnclosingModuleDefinition),
        _ => (null, null)
      }
    };
  }
}
