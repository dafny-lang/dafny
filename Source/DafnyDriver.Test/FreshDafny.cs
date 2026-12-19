using System.Reflection;
using System.Runtime.Loader;

namespace DafnyDriver.Test;

/// <summary>
/// Loads Dafny's own assemblies anew, so that a test gets static state in which no class has been used yet, whatever
/// the other tests of this process used. The assemblies they depend on stay shared with the default context, so values
/// of their types can pass between the two.
/// </summary>
public sealed class FreshDafny() : AssemblyLoadContext("Dafny with fresh static state") {
  private static readonly HashSet<string> Own =
    ["DafnyCore", "DafnyDriver", "DafnyLanguageServer", "DafnyPipeline", "DafnyTestGeneration"];

  protected override Assembly? Load(AssemblyName assemblyName) =>
    Own.Contains(assemblyName.Name!) ? LoadFromAssemblyPath(Path.Combine(AppContext.BaseDirectory, assemblyName.Name + ".dll")) : null;

  /// <summary>
  /// This context's copy of a type of Dafny's own assemblies.
  /// </summary>
  public Type Copy(Type type) =>
    LoadFromAssemblyName(type.Assembly.GetName()).GetType(type.FullName!, throwOnError: true)!;

  public object? Call(Type type, string method, params object?[] arguments) =>
    Copy(type).GetMethod(method)!.Invoke(null, BindingFlags.DoNotWrapExceptions, null, arguments, null);
}
