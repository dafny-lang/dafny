using System;
using System.Collections.Generic;

namespace Microsoft.Dafny;

public class ModuleSignature {
  // Null for the empty signature of a failed import or of a module whose export sets lack a default one. Left oblivious
  // because declaring it nullable would flag many readers that can rule both cases out.
#nullable disable
  public VisibilityScope VisibilityScope = null;
#nullable restore
  public Dictionary<string, ModuleDecl> ShadowedImportedModules = new();
  public Dictionary<string, TopLevelDecl> TopLevels = new();
  public Dictionary<string, ModuleExportDecl> ExportSets = new();
  public Dictionary<string, Tuple<DatatypeCtor, bool>> Ctors = new();
  public Dictionary<string, MemberDecl> StaticMembers = new();
  // Null when VisibilityScope is, and for ModuleResolver.MergeSignature's result unless its caller sets it.
  public ModuleDefinition? ModuleDef = null;
  public ModuleSignature? Refines = null;
  public bool IsAbstract = false;
  public ModuleSignature() { }
  public int? ResolvedHash { get; set; }
}