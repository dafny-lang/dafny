using System.Collections.Generic;
using Microsoft.Boogie;

namespace Dafny;

public record CanVerifyPartsIdentified(ICanVerify CanVerify, IReadOnlyList<IVerificationTask> Parts) : ICompilationEvent {
}