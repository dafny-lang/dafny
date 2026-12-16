using System.Collections;
using System.CommandLine;
using System.CommandLine.Completions;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using Microsoft.Dafny;

namespace DafnyCore.Test;

/// <summary>
/// Other tests may already have registered everything, so each case that uses static state loads its own copy of
/// DafnyCore, in which no class has been used yet.
/// </summary>
public class RegistrationsTest {

  private static readonly Lazy<List<string>> RegisteredByRegistrationMethods = new(() => {
    var core = FreshDafnyCore();
    foreach (var register in RegistrationMethods(core)) {
      register.Invoke(null, null);
    }
    return Registered(core).ToList();
  });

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

    Assert.Empty(RegisteredByRegistrationMethods.Value.Except(Registered(core)));
  }

  [Fact]
  public void StaticConstructorsRegisterNothing() {
    var core = FreshDafnyCore();
    foreach (var type in core.GetTypes().Where(type => !type.ContainsGenericParameters && type.Name != nameof(Registrations))) {
      RuntimeHelpers.RunClassConstructor(type.TypeHandle);
    }

    Assert.Empty(Registered(core));
  }

  [Fact]
  public void RegisteringAddsNoValidation() {
    var core = FreshDafnyCore();
    var options = core.GetTypes().Where(type => !type.ContainsGenericParameters)
      .SelectMany(type => type.GetFields(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static | BindingFlags.DeclaredOnly))
      .Where(field => field.FieldType.IsAssignableTo(typeof(Option)))
      .Select(field => field.GetValue(null)).OfType<Option>().ToList();
    var validation = options.Select(Validation).ToList();

    Copy(core, typeof(Registrations)).GetMethod(nameof(Registrations.Ensure))!.Invoke(null, null);

    Assert.Equal(validation, options.Select(Validation));
  }

  /// <summary>
  /// Once a hiding method is deleted, Registrations would call the hidden one instead, without an error.
  /// </summary>
  [Fact]
  public void NoRegistrationMethodHidesAnother() {
    var methods = RegistrationMethods(typeof(Registrations).Assembly).ToList();
    Assert.Empty(methods
      .Where(method => methods.Any(other => other.Name == method.Name && method.DeclaringType!.IsSubclassOf(other.DeclaringType!)))
      .Select(method => $"{method.DeclaringType!.Name}.{method.Name}"));
  }

  /// <summary>
  /// Registering an option is what lets it be repeated, and in this copy nothing has registered before the attribute
  /// is parsed.
  /// </summary>
  [Fact]
  public async Task ParsingAnOptionsAttributeRegistersFirst() {
    var core = FreshDafnyCore();
    var reporter = Activator.CreateInstance(Copy(core, typeof(BatchErrorReporter)), NewOptions(core))!;
    await (Task)Copy(core, typeof(ProgramParser)).GetMethod(nameof(ProgramParser.Parse))!.Invoke(null,
      ["module {:options \"--function-syntax:4\", \"--function-syntax:3\"} M { }", new Uri("untitled:options"), reporter])!;

    var messages = (IEnumerable)reporter.GetType().GetField(nameof(BatchErrorReporter.AllMessages))!.GetValue(reporter)!;
    Assert.Empty(messages.Cast<object>().Select(message => message.ToString()));
  }

  /// <summary>
  /// Project files and .doo manifests parse their options this way, and in this copy nothing has registered before.
  /// </summary>
  [Fact]
  public void ParsingAnOptionAloneRegistersFirst() {
    var core = FreshDafnyCore();
    var option = Copy(core, typeof(Function)).GetField(nameof(Function.FunctionSyntaxOption))!.GetValue(null);
    var result = (ParseResult)Copy(core, typeof(CommandLineOptionExtensions)).GetMethod(nameof(CommandLineOptionExtensions.ParseAlone))!
      .Invoke(null, [option, new[] { "--function-syntax:3", "--function-syntax:4" }])!;

    Assert.Empty(result.Errors.Select(error => error.Message));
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

  private static Assembly FreshDafnyCore() =>
    new AssemblyLoadContext("DafnyCore with fresh static state").LoadFromAssemblyPath(typeof(DafnyOptions).Assembly.Location);

  private static System.Type Copy(Assembly core, System.Type type) => core.GetType(type.FullName!)!;

  /// <summary>
  /// An option's validators, and its completions, which AcceptOnlyFromAmong restricts to the values it accepts.
  /// </summary>
  private static string Validation(Option option) =>
    $"{option.Name}: {option.Validators.Count} validators, completions {string.Join(" ", option.GetCompletions(CompletionContext.Empty).Select(completion => completion.Label))}";

  /// <summary>
  /// Found by prefix, not taken from Registrations or a list of names, so that the theory catches a registration method
  /// of any kind that Registrations does not call.
  /// </summary>
  private static IEnumerable<MethodInfo> RegistrationMethods(Assembly core) =>
    core.GetTypes().SelectMany(type => type.GetMethods(BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.DeclaredOnly))
      .Where(method => method.Name.StartsWith("Register") && method.GetParameters().Length == 0 && method.ReturnType == typeof(void));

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
