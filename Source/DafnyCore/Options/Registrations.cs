using System.Diagnostics;
using System.Runtime.CompilerServices;
using Microsoft.Dafny.Compilers;
using Microsoft.Dafny.Plugins;

namespace Microsoft.Dafny;

/// <summary>
/// The registries that DafnyCore fills call Ensure before they are read, so that what they contain does not depend on
/// which classes were used before. Calling Ensure runs the static constructor, which runs the static constructors that
/// register options, errors and embedded files; readers on other threads wait for it. A lock instead could deadlock
/// with one of those static constructors.
/// </summary>
public static class Registrations {

  private static readonly bool registered;

  static Registrations() {
    foreach (var type in new[] {
      typeof(Auditor.Auditor),
      typeof(BoogieOptionBag),
      typeof(CommonOptionBag),
      typeof(DafnyFile),
      typeof(DafnyMain),
      typeof(DafnyProject),
      typeof(DeveloperOptionBag),
      typeof(Function),
      typeof(GeneratorErrors),
      typeof(GenericErrors),
      typeof(GoBackend),
      typeof(IExecutableBackend),
      typeof(InternalDocstringRewritersPluginConfiguration),
      typeof(JavaBackend),
      typeof(MethodOrConstructor),
      typeof(MethodOrFunction),
      typeof(ModuleDefinition),
      typeof(ParseErrors),
      typeof(Printer),
      typeof(PrintStmt),
      typeof(PythonBackend),
      typeof(ResolutionErrors),
      typeof(RunAllTestsMainMethod),
      typeof(RustBackend),
      typeof(DafnyCore.Snippets),
    }) {
      RuntimeHelpers.RunClassConstructor(type.TypeHandle);
    }
    registered = true;
  }

  public static void Ensure() {
    Debug.Assert(registered, "A registry was read while registering, before everything was registered");
  }
}
