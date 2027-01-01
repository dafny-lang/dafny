using System.IO;
using System.Threading;
using System.Threading.Tasks;
using Xunit;

namespace XUnitExtensions.Lit;

public class NotCommand : ILitCommand {
  private readonly ILitCommand operand;

  public NotCommand(ILitCommand operand) {
    this.operand = operand;
  }

  public async Task<int> Execute(TextReader inputReader,
    TextWriter outputWriter, TextWriter errorWriter, CancellationToken cancellationToken) {
    var exitCode = await operand.Execute(inputReader, outputWriter, errorWriter, cancellationToken);
    return exitCode == 0 ? 1 : 0;
  }

  public override string ToString() {
    return $"! {operand}";
  }
}