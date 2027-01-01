using System;

namespace Dafny;

public record InternalCompilationException(MessageSource Source, Exception Exception) : ICompilationEvent {
}