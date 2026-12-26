#nullable enable
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// Compares a type in the body of a refining method with a type in the body of the method that it refines. The refining
/// module has a declaration of its own for each type that the refined module declares, so the types cannot just be equal.
/// </summary>
internal class RefinementTypeComparer(ModuleDefinition refining, ModuleDefinition refined) {

  /// <summary>
  /// Whether "refiningType" has the same meaning in the refining module as "refinedType" has in the refined module. A type
  /// synonym stands for its right-hand side, and an abstract type that the refining module replaces by a synonym stands for
  /// the right-hand side of that synonym. A subset type is not the same as its base type.
  /// </summary>
  public bool SameType(Type refiningType, Type refinedType) {
    refiningType = refiningType.Normalize();
    refinedType = refinedType.Normalize();
    var refiningUdt = refiningType as UserDefinedType;
    var refinedUdt = refinedType as UserDefinedType;
    if (refiningUdt?.ResolvedClass is { } refiningDecl && refinedUdt?.ResolvedClass is { } refinedDecl &&
        Corresponds(refiningDecl, refinedDecl) && SameTypes(refiningType.TypeArgs, refinedType.TypeArgs)) {
      return true;
    }
    if (refiningUdt?.ResolvedClass is TypeSynonymDeclBase refiningSynonym && refiningSynonym is not SubsetTypeDecl) {
      return SameType(refiningSynonym.RhsWithArgumentIgnoringScope(refiningType.TypeArgs), refinedType);
    }
    if (refinedUdt?.ResolvedClass is TypeSynonymDeclBase refinedSynonym && refinedSynonym is not SubsetTypeDecl) {
      return SameType(refiningType, refinedSynonym.RhsWithArgumentIgnoringScope(refinedType.TypeArgs));
    }
    if (refinedUdt?.ResolvedClass is AbstractTypeDecl abstractType) {
      var synonym = refining.TopLevelDecls.OfType<TypeSynonymDeclBase>().FirstOrDefault(d => Corresponds(d, abstractType));
      return synonym is not (null or SubsetTypeDecl) &&
             SameType(refiningType, synonym.RhsWithArgumentIgnoringScope(refinedType.TypeArgs));
    }
    if (refiningUdt != null || refinedUdt != null) {
      return false;
    }
    return refiningType.GetType() == refinedType.GetType() && SameTypes(refiningType.TypeArgs, refinedType.TypeArgs) &&
           (refiningType, refinedType) switch {
             (BitvectorType a, BitvectorType b) => a.Width == b.Width,
             (SetType a, SetType b) => a.Finite == b.Finite,
             (MapType a, MapType b) => a.Finite == b.Finite,
             _ => true
           };
  }

  private bool SameTypes(List<Type> refiningTypes, List<Type> refinedTypes) {
    return refiningTypes.Count == refinedTypes.Count &&
           refiningTypes.Zip(refinedTypes).All(pair => SameType(pair.First, pair.Second));
  }

  /// <summary>
  /// Whether "refiningDecl" is what the refining module has for "refinedDecl": the same declaration, a copy, or a refinement.
  /// </summary>
  private bool Corresponds(TopLevelDecl refiningDecl, TopLevelDecl refinedDecl) {
    if (refiningDecl == refinedDecl) {
      return true;
    }
    if (refiningDecl.Name != refinedDecl.Name) {
      return false;
    }
    if (refiningDecl is TypeParameter a && refinedDecl is TypeParameter b) {
      // The two types are used in corresponding methods, and a refining declaration keeps the names of the type parameters.
      return a.Parent is TopLevelDecl == b.Parent is TopLevelDecl;
    }
    // "C" and "C?" have declarations of the same name
    return refiningDecl is not TypeParameter && refinedDecl is not TypeParameter &&
           refiningDecl is NonNullTypeDecl == refinedDecl is NonNullTypeDecl &&
           Corresponds(refiningDecl.EnclosingModuleDefinition, refinedDecl.EnclosingModuleDefinition);
  }

  private bool Corresponds(ModuleDefinition? refiningModule, ModuleDefinition? refinedModule) {
    if (refiningModule == refinedModule) {
      return true;
    }
    if (refiningModule == null || refinedModule == null) {
      return false;
    }
    if (refinedModule == refined) {
      return refiningModule == refining;
    }
    // a nested module or an import, where the refining module may have bound an abstract import to another module
    if (refined.TopLevelDecls.OfType<ModuleDecl>().Any(d => d.Signature?.ModuleDef == refinedModule &&
          refining.TopLevelDecls.OfType<ModuleDecl>().Any(e => e.Name == d.Name && e.Signature?.ModuleDef == refiningModule))) {
      return true;
    }
    // a module inside a nested module
    return refiningModule.Name == refinedModule.Name &&
           refiningModule.EnclosingModule != null && refinedModule.EnclosingModule != null &&
           Corresponds(refiningModule.EnclosingModule, refinedModule.EnclosingModule);
  }
}
