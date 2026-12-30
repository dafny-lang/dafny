using System;
using Microsoft.Boogie;

namespace Dafny;

public record BoogieException(ICanVerify CanVerify, IVerificationTask Task, Exception Exception) : ICompilationEvent;