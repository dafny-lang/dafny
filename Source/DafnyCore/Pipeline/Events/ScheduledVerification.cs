namespace Dafny;

public record ScheduledVerification(ICanVerify CanVerify) : ICompilationEvent {
}