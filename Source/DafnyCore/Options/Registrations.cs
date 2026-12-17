#nullable disable
using System.Diagnostics;
using Microsoft.Dafny.Compilers;
using Microsoft.Dafny.Plugins;

namespace Microsoft.Dafny;

/// <summary>
/// Every reader of a registry that DafnyCore fills calls Ensure first. Ensure runs the static constructor, which calls
/// the Register* methods below once; readers on other threads wait for it. No other static constructor in DafnyCore
/// registers anything.
/// </summary>
public static class Registrations {

  private static readonly bool registered;

  static Registrations() {
    Auditor.Auditor.RegisterOptions();
    BoogieOptionBag.RegisterOptions();
    CommonOptionBag.RegisterOptions();
    DafnyFile.RegisterOptions();
    DafnyMain.RegisterEmbeddedFiles();
    DafnyProject.RegisterOptions();
    DeveloperOptionBag.RegisterOptions();
    Function.RegisterOptions();
    GeneratorErrors.RegisterErrors();
    GenericErrors.RegisterErrors();
    GoBackend.RegisterOptions();
    IExecutableBackend.RegisterSharedOptions();
    InternalDocstringRewritersPluginConfiguration.RegisterOptions();
    JavaBackend.RegisterOptions();
    MethodOrConstructor.RegisterOptions();
    MethodOrFunction.RegisterSharedOptions();
    ModuleDefinition.RegisterOptions();
    ParseErrors.RegisterErrors();
    Printer.RegisterOptions();
    PrintStmt.RegisterOptions();
    PythonBackend.RegisterOptions();
    ResolutionErrors.RegisterErrors();
    RunAllTestsMainMethod.RegisterOptions();
    RustBackend.RegisterOptions();
    DafnyCore.Snippets.RegisterOptions();
    registered = true;
  }

  public static void Ensure() {
    Debug.Assert(registered, "A registry was read while registering, before everything was registered");
  }
}
