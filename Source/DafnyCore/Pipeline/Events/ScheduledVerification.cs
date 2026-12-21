#nullable disable
namespace Microsoft.Dafny;

public record ScheduledVerification(ICanVerify CanVerify) : ICompilationEvent {
}