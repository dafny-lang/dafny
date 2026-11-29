using System.CommandLine;
using System.Diagnostics;
using System.IO.Compression;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;

namespace Scripts;

public static class CheckOptimizedPackages {
  public static Command GetCommand() {
    var result = new Command("check-optimized-packages", "Fail if an assembly in the lib folder of a NuGet package was compiled without optimizations");
    var packagesArgument = new Argument<FileInfo[]>("packages") { Arity = ArgumentArity.OneOrMore };
    result.AddArgument(packagesArgument);
    result.SetHandler(context => {
      context.ExitCode = Check(context.ParseResult.GetValueForArgument(packagesArgument));
    });
    return result;
  }

  private static int Check(IEnumerable<FileInfo> packages) {
    var assemblies = 0;
    var unoptimized = 0;
    foreach (var package in packages) {
      using var archive = ZipFile.OpenRead(package.FullName);
      foreach (var entry in archive.Entries.Where(e => e.FullName.StartsWith("lib/") && e.FullName.EndsWith(".dll"))) {
        using var assembly = new MemoryStream();
        using (var entryStream = entry.Open()) {
          entryStream.CopyTo(assembly);
        }
        assembly.Position = 0;
        using var reader = new PEReader(assembly);
        assemblies++;
        if (DisablesOptimizations(reader.GetMetadataReader())) {
          Console.Error.WriteLine($"{package.Name}: {entry.FullName} was compiled without optimizations");
          unoptimized++;
        }
      }
    }
    if (assemblies == 0) {
      Console.Error.WriteLine("No package has an assembly in its lib folder");
      return 1;
    }
    Console.WriteLine($"{assemblies - unoptimized} of {assemblies} assemblies were compiled with optimizations");
    return unoptimized == 0 ? 0 : 1;
  }

  private static bool DisablesOptimizations(MetadataReader metadata) {
    foreach (var handle in metadata.GetAssemblyDefinition().GetCustomAttributes()) {
      var attribute = metadata.GetCustomAttribute(handle);
      if (attribute.Constructor.Kind != HandleKind.MemberReference) {
        continue;
      }
      var constructor = metadata.GetMemberReference((MemberReferenceHandle)attribute.Constructor);
      if (constructor.Parent.Kind != HandleKind.TypeReference ||
          metadata.GetString(metadata.GetTypeReference((TypeReferenceHandle)constructor.Parent).Name) != nameof(DebuggableAttribute)) {
        continue;
      }
      var value = metadata.GetBlobReader(attribute.Value);
      value.ReadUInt16(); // prolog
      // The C# compiler uses the DebuggableAttribute(DebuggingModes) constructor.
      return ((DebuggableAttribute.DebuggingModes)value.ReadInt32()).HasFlag(DebuggableAttribute.DebuggingModes.DisableOptimizations);
    }
    return false;
  }
}
