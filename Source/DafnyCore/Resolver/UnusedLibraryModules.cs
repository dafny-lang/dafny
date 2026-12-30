#nullable enable
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using DafnyCore;
using Microsoft.Dafny.Compilers;

namespace Microsoft.Dafny;

/// <summary>
/// Takes the library modules that a program does not use out of it before resolution, so that a program that imports
/// one module of the standard libraries does not resolve all of them. It only takes out modules of .doo files passed
/// with --library, and of the standard libraries: those were resolved and verified when the .doo files were built.
/// It runs after the module names are bound, which reports missing and duplicate modules. The modules that it keeps
/// over-approximate what resolution and compilation can reach, and include those whose clashes resolution reports
/// later. Other errors and warnings in the modules that it takes out are not reported.
/// </summary>
public static class UnusedLibraryModules {

  // Dafny sources, libraries and projects; other inputs are code in a target language.
  private static bool IsDafnyInput(Uri uri) =>
    !uri.IsFile || Path.GetExtension(uri.LocalPath).ToLower() is
      DafnyFile.DafnyFileExtension or ".dfyi" or DooFile.Extension or DafnyProject.Extension;

  /// Returns whether it takes out any module.
  public static bool Remove(Program program) {
    var options = program.Options;
    if (!(options.ResolveOnlyUsedLibraryModules || options.Backend is LibraryBackend) ||
        options.DafnyPrintResolvedFile != null || options.Get(CommonOptionBag.ShowHints) ||
        options.Get(CommonOptionBag.InputType) == CommonOptionBag.InputTypeEnum.Binary ||
        options.Get(CommonOptionBag.ExecutionCoverageReport) != null ||
        options.Get(CommonOptionBag.VerificationCoverageReport) != null ||
        // Code in the target language can use any library module, and --main-method can name a method of one.
        (options.RunAfterCompile &&
         ((options.MainMethod != null && options.MainMethod != RunAllTestsMainMethod.SyntheticTestMainName) ||
          !options.CliRootSourceUris.All(IsDafnyInput)))) {
      return false;
    }

    var compilation = program.Compilation;
    var standardLibraries = DafnyMain.StandardLibrariesDooUriTarget.Values.Append(DafnyMain.StandardLibrariesDooUri)
      .ToHashSet();

    // A .doo file passed as an input is part of the program, unlike one passed with --library.
    bool IsRemovable(ModuleDecl decl) {
      var uri = decl.Origin.Uri;
      if (uri == null || !compilation.AlreadyVerifiedRoots.Contains(uri)) {
        return false;
      }
      return standardLibraries.Contains(uri) ||
             (compilation.AlreadyCompiledRoots.Contains(uri) &&
              uri.AbsolutePath.EndsWith(DooFile.Extension, StringComparison.OrdinalIgnoreCase));
    }

    var parents = new Dictionary<ModuleDecl, LiteralModuleDecl>();
    var all = new List<ModuleDecl>();
    var anyRemovable = false;
    void Collect(LiteralModuleDecl literal) {
      foreach (var child in literal.ModuleDef.TopLevelDecls.OfType<ModuleDecl>()) {
        parents[child] = literal;
        all.Add(child);
        anyRemovable |= IsRemovable(child);
        if (child is LiteralModuleDecl childLiteral) {
          Collect(childLiteral);
        }
      }
    }
    Collect(program.DefaultModule);
    if (!anyRemovable) {
      return false;
    }

    // Modules kept with everything in them, and modules kept for their own declarations and imports only.
    var whole = new HashSet<ModuleDecl>();
    var shallow = new HashSet<ModuleDecl>();
    var worklist = new Stack<ModuleDecl>();

    void KeepWhole(ModuleDecl decl) {
      if (whole.Add(decl)) {
        worklist.Push(decl);
      }
    }

    void KeepShallow(ModuleDecl decl) {
      if (!whole.Contains(decl) && shallow.Add(decl)) {
        worklist.Push(decl);
      }
    }

    IEnumerable<ModuleDecl> Children(ModuleDecl decl) =>
      decl is LiteralModuleDecl literal ? literal.ModuleDef.TopLevelDecls.OfType<ModuleDecl>() : [];

    // The names that occur in the declarations of a module other than its submodules and imports.
    HashSet<string> MentionedNames(LiteralModuleDecl literal) {
      var names = new HashSet<string>();
      void AddTokens(INode node) {
        if (node.Origin.EntireRange is not { } range || range.StartToken.Uri == null) {
          return;
        }
        for (var token = range.StartToken; token != null; token = token.Next) {
          names.Add(token.val);
          if (token == range.EndToken || token.Uri != range.StartToken.Uri || token.pos > range.EndToken.pos) {
            break;
          }
        }
      }
      foreach (var decl in literal.ModuleDef.TopLevelDecls) {
        if (decl is DefaultClassDecl defaultClass) {
          defaultClass.Members.ForEach(AddTokens);
        } else if (decl is not (LiteralModuleDecl or AliasModuleDecl or AbstractModuleDecl)) {
          AddTokens(decl);
        }
      }
      return names;
    }

    // The modules that the name `qid` could denote, looked up from the module that resolution has bound its root to.
    // The modules on the way are added to `path`. Returns null if the name goes through an import.
    List<ModuleDecl>? Targets(ModuleQualifiedId qid, List<ModuleDecl> path) {
      var current = qid.Root is { } root ? new List<ModuleDecl> { root } : [];
      for (var i = 1; i < qid.Path.Count; i++) {
        if (current.Any(m => m is not LiteralModuleDecl)) {
          path.AddRange(current);
          return null;
        }
        path.AddRange(current);
        current = current.SelectMany(Children).Where(m => m.Name == qid.Path[i].Value).ToList();
      }
      return current;
    }

    // Keeps the modules that a qualified name could denote whole, and the modules on the way to them shallow. An
    // import on the way is kept whole, which keeps what it imports whole, and a name that is not found keeps the module
    // in which the lookup stopped whole, since resolution will report it or find it in a way not modeled here.
    void KeepTargets(ModuleQualifiedId qid) {
      var path = new List<ModuleDecl>();
      var targets = Targets(qid, path);
      foreach (var decl in path) {
        if (decl is LiteralModuleDecl) {
          KeepShallow(decl);
        } else {
          KeepWhole(decl);
        }
      }
      if (targets == null) {
        return;
      }
      if (!targets.Any() && path.LastOrDefault() is { } last) {
        KeepWhole(last);
      }
      foreach (var decl in targets) {
        KeepWhole(decl);
      }
    }

    // The name that an import, refinement or replacement refers to.
    ModuleQualifiedId? TargetName(ModuleDecl decl) => decl switch {
      AliasModuleDecl alias => alias.TargetQId,
      AbstractModuleDecl abstractDecl => abstractDecl.QId,
      LiteralModuleDecl { ModuleDef.Implements: { } implements } => implements.Target,
      _ => null
    };

    void Process(ModuleDecl decl) {
      if (TargetName(decl) is { } targetName) {
        KeepTargets(targetName);
      }
      if (decl is LiteralModuleDecl literal) {
        var keepAllChildren = whole.Contains(literal) ||
                              literal.ModuleDef.Implements is { Kind: ImplementationKind.Refinement };
        var mentioned = keepAllChildren ? null : MentionedNames(literal);
        foreach (var child in Children(literal)) {
          if (child is not LiteralModuleDecl || mentioned == null || mentioned.Contains(child.Name)) {
            KeepWhole(child);
          }
        }
      }
    }

    // The attributes of a module, of its own declarations other than modules, and of their members.
    IEnumerable<Attributes?> OwnAttributes(LiteralModuleDecl literal) {
      yield return literal.ModuleDef.Attributes;
      foreach (var decl in literal.ModuleDef.TopLevelDecls.Where(d => d is not ModuleDecl)) {
        yield return decl.Attributes;
        if (decl is TopLevelDeclWithMembers withMembers) {
          foreach (var member in withMembers.Members) {
            yield return member.Attributes;
          }
        }
      }
    }

    // Whether a module, one of its own declarations, or one of their members is extern, a test or a Main method, or a
    // module it refines is.
    bool MustBeCompiled(LiteralModuleDecl literal, ISet<LiteralModuleDecl> seen) {
      static bool IsExternOrEntry(Attributes? attributes) =>
        Attributes.Contains(attributes, "extern") || Attributes.Contains(attributes, "test") ||
        Attributes.Contains(attributes, "main") ||
        attributes.AsEnumerable().OfType<UserSuppliedAtAttribute>()
          .Any(at => at.Arg is NameSegment { Name: "Test" } or ApplySuffix { Lhs: NameSegment { Name: "Test" } });
      if (OwnAttributes(literal).Any(IsExternOrEntry) ||
          literal.ModuleDef.TopLevelDecls.OfType<TopLevelDeclWithMembers>()
            .Any(decl => decl.Members.Any(member => member is Method { Name: "Main" }))) {
        return true;
      }
      return literal.ModuleDef.Implements is { Kind: ImplementationKind.Refinement } implements && seen.Add(literal) &&
             (Targets(implements.Target, []) is not { } bases ||
              bases.OfType<LiteralModuleDecl>().Any(b => MustBeCompiled(b, seen)));
    }

    // The full name of a module, with its enclosing modules.
    string FullName(ModuleDecl decl) {
      var names = new List<string>();
      for (ModuleDecl? d = decl; d != null && d != program.DefaultModule; d = parents.GetValueOrDefault(d)) {
        names.Add(d.Name);
      }
      names.Reverse();
      return string.Join(".", names);
    }

    KeepShallow(program.DefaultModule);
    foreach (var decl in all.Where(decl => !IsRemovable(decl) && decl.Origin.Uri != null)) {
      KeepWhole(decl);
    }
    if (options.RunAfterCompile) {
      foreach (var literal in all.OfType<LiteralModuleDecl>()
                 .Where(l => IsRemovable(l) && MustBeCompiled(l, new HashSet<LiteralModuleDecl>()))) {
        KeepWhole(literal);
      }
    }

    // An extern name of the program's own declarations can denote a library module's compiled code: each one keeps the
    // library module with the longest name that it starts with, as written in Dafny or with underscores.
    var removableModules = all.OfType<LiteralModuleDecl>().Where(IsRemovable)
      .Select(l => (Module: l, Name: FullName(l))).ToList();
    bool StartsWithName(string externName, string moduleName) =>
      externName == moduleName || externName.StartsWith(moduleName + ".") || externName.StartsWith(moduleName + "_");
    var externNames = all.OfType<LiteralModuleDecl>().Where(l => !IsRemovable(l)).Prepend(program.DefaultModule)
      .SelectMany(OwnAttributes).SelectMany(a => a.AsEnumerable()).Where(a => a.Name == "extern")
      .SelectMany(a => a.Args).OfType<StringLiteralExpr>().Select(e => e.Value).OfType<string>();
    foreach (var externName in externNames) {
      var named = removableModules
        .Where(m => StartsWithName(externName, m.Name) || StartsWithName(externName, m.Name.Replace('.', '_')))
        .OrderByDescending(m => m.Name.Length).FirstOrDefault();
      if (named.Module != null) {
        KeepWhole(named.Module);
      }
    }

    // Modules whose compiled names can be the same: their extern name, or their name as written in Dafny or with
    // underscores.
    IEnumerable<string> CompiledNames(LiteralModuleDecl literal) =>
      Attributes.FindExpressions(literal.ModuleDef.Attributes, "extern") is
        [StringLiteralExpr { Value: string name }, ..]
        ? [name]
        : [FullName(literal), FullName(literal).Replace('.', '_')];
    var compiledNameClashes = all.OfType<LiteralModuleDecl>()
      .SelectMany(l => CompiledNames(l).Distinct().Select(name => (Name: name, Module: l)))
      .GroupBy(entry => entry.Name).Where(group => group.Count() > 1);
    foreach (var (_, module) in compiledNameClashes.SelectMany(group => group)) {
      KeepWhole(module);
    }

    // Modules whose name another declaration of the same parent has.
    foreach (var literal in all.OfType<LiteralModuleDecl>().Prepend(program.DefaultModule)) {
      var otherNames = literal.ModuleDef.TopLevelDecls.Where(d => d is not ModuleDecl)
        .SelectMany(d => d is DefaultClassDecl defaultClass ? defaultClass.Members.Select(m => m.Name) : new[] { d.Name })
        .ToHashSet();
      foreach (var module in Children(literal).Where(m => m is not ModuleExportDecl && otherNames.Contains(m.Name))) {
        KeepWhole(module);
      }
    }

    // Modules that replace a module that another module also replaces, or whose replaced module is not clear.
    var replacements = all.OfType<LiteralModuleDecl>()
      .Where(l => l.ModuleDef.Implements is { Kind: ImplementationKind.Replacement })
      .Select(l => (Replacement: l, Targets: Targets(l.ModuleDef.Implements!.Target, [])))
      .ToList();
    foreach (var (replacement, targets) in replacements) {
      if (targets == null || replacements.Any(r => r.Replacement != replacement && r.Targets != null &&
                                                   r.Targets.Intersect(targets).Any())) {
        KeepWhole(replacement);
      }
    }

    do {
      while (worklist.TryPop(out var decl)) {
        Process(decl);
      }

      // Keep what encloses the modules that are kept.
      foreach (var decl in whole.Concat(shallow).ToList()) {
        for (var parent = parents.GetValueOrDefault(decl); parent != null; parent = parents.GetValueOrDefault(parent)) {
          KeepShallow(parent);
        }
      }

      // Keep the modules that replace a module that is kept.
      foreach (var (replacement, targets) in replacements) {
        if (!whole.Contains(replacement) && targets!.Any(t => whole.Contains(t) || shallow.Contains(t))) {
          KeepWhole(replacement);
        }
      }
    } while (worklist.Any());

    bool IsKept(TopLevelDecl decl) => decl is not LiteralModuleDecl || whole.Contains(decl) || shallow.Contains(decl);
    var removed = 0;
    foreach (var literal in shallow.OfType<LiteralModuleDecl>()) {
      removed += literal.ModuleDef.SourceDecls.RemoveAll(d => !IsKept(d));
      removed += literal.ModuleDef.ResolvedPrefixNamedModules.RemoveAll(d => !IsKept(d));
    }
    return removed > 0;
  }
}
