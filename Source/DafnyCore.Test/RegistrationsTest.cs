using System.Collections;
using System.CommandLine;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using Microsoft.Dafny;

namespace DafnyCore.Test;

/// <summary>
/// Other tests may already have registered everything, so each test loads its own copy of DafnyCore, in which no
/// class has been used yet.
/// </summary>
public class RegistrationsTest {

  [Fact]
  public void EnsureRunsEveryStaticConstructorThatRegisters() {
    var core = FreshDafnyCore();
    Ensure(core);
    var registered = Registered(core).ToList();
    foreach (var type in core.GetTypes().Where(type => !type.ContainsGenericParameters)) {
      RuntimeHelpers.RunClassConstructor(type.TypeHandle);
    }

    Assert.Empty(Registered(core).Except(registered));
  }

  [Theory]
  [InlineData(nameof(OptionRegistry.CheckOptionsAreKnown))]
  [InlineData(nameof(OptionRegistry.GlobalCheck))]
  [InlineData(nameof(OptionRegistry.GlobalOptions))]
  [InlineData(nameof(OptionRegistry.ModuleOptions))]
  [InlineData(nameof(OptionRegistry.TranslationOptions))]
  [InlineData(nameof(ErrorRegistry.GetAction))]
  [InlineData(nameof(ErrorRegistry.GetDetail))]
  [InlineData(nameof(DafnyOptions.CreateUsingOldParser))]
  [InlineData(nameof(DafnyOptions.ApplyBinding))]
  [InlineData(nameof(DafnyFile.CreateAndValidate))]
  public async Task ReadingARegistryRegistersEverythingFirst(string reader) {
    var core = FreshDafnyCore();
    await Read(core, reader);
    var registered = Registered(core).ToList();
    Ensure(core);

    Assert.Empty(Registered(core).Except(registered));
  }

  private static async Task Read(Assembly core, string reader) {
    var unregistered = new Option<bool>("--unregistered");
    object? Call(System.Type type, object? instance, object?[] arguments) =>
      Copy(core, type).GetMethod(reader)!.Invoke(instance, arguments);
    switch (reader) {
      case nameof(OptionRegistry.CheckOptionsAreKnown):
        Call(typeof(OptionRegistry), null, [Array.Empty<Option>()]);
        break;
      case nameof(OptionRegistry.GlobalCheck):
        Call(typeof(OptionRegistry), null, [unregistered]);
        break;
      case nameof(ErrorRegistry.GetAction) or nameof(ErrorRegistry.GetDetail):
        Call(typeof(ErrorRegistry), null, ["unregistered"]);
        break;
      case nameof(DafnyOptions.CreateUsingOldParser):
        Call(typeof(DafnyOptions), null, [TextWriter.Null, null, Array.Empty<string>()]);
        break;
      case nameof(DafnyOptions.ApplyBinding):
        Call(typeof(DafnyOptions), NewOptions(core), [unregistered]);
        break;
      case nameof(DafnyFile.CreateAndValidate): {
          var options = NewOptions(core);
          var reporter = Activator.CreateInstance(Copy(core, typeof(BatchErrorReporter)), options);
          var fileSystem = Copy(core, typeof(OnDiskFileSystem)).GetField(nameof(OnDiskFileSystem.Instance))!.GetValue(null);
          // An unknown extension, so that only the registries are consulted.
          var files = (IAsyncEnumerable<object>)Call(typeof(DafnyFile), null, [fileSystem, reporter, options,
            new Uri("file:///unregistered.unknown"), null, false, null])!;
          await files.GetAsyncEnumerator().MoveNextAsync();
          break;
        }
      default:
        Copy(core, typeof(OptionRegistry)).GetProperty(reader)!.GetValue(null);
        break;
    }
  }

  private static object NewOptions(Assembly core) =>
    Activator.CreateInstance(Copy(core, typeof(DafnyOptions)), TextReader.Null, TextWriter.Null, TextWriter.Null)!;

  private static void Ensure(Assembly core) =>
    Copy(core, typeof(Registrations)).GetMethod(nameof(Registrations.Ensure))!.Invoke(null, null);

  private static Assembly FreshDafnyCore() =>
    new AssemblyLoadContext("DafnyCore with fresh static state").LoadFromAssemblyPath(typeof(Registrations).Assembly.Location);

  private static System.Type Copy(Assembly core, System.Type type) => core.GetType(type.FullName!)!;

  private static IEnumerable<string> Registered(Assembly core) {
    (System.Type Type, string Field)[] registries = [
      (typeof(DafnyOptions), "legacyUis"),
      (typeof(DafnyOptions), "legacyBindings"),
      (typeof(OptionRegistry), "OptionScopes"),
      (typeof(ErrorRegistry), "errorDetailMap"),
      (typeof(DafnyFile), "ExternallyVisibleEmbeddedFiles"),
    ];
    foreach (var (type, field) in registries) {
      var registry = Copy(core, type).GetField(field, BindingFlags.NonPublic | BindingFlags.Static)!.GetValue(null)!;
      foreach (var entry in registry is IDictionary dictionary ? dictionary.Keys : (IEnumerable)registry) {
        yield return $"{type.Name}.{field}: {entry}";
      }
    }
  }
}
