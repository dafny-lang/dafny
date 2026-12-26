using System.CommandLine;
using IntegrationTests;

namespace Scripts;

public class MainClass {
  public static Task<int> Main(string[] args) {
    var root = new RootCommand("Various scripts that help develop Dafny");
    root.Add(UpdateTests.GetCommand());
    root.Add(SyntaxSchemaGenerator.GetCommand());
    root.Add(SyntaxDeserializerGenerator.GetCommand());
    root.Add(SourceToBinary.GetCommand(Console.Out));
    root.Add(CheckOptimizedPackages.GetCommand());
    return root.Parse(args).InvokeAsync();
  }
}