using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;

namespace Dafny;

public record FinishedResolution(ResolutionResult Result) : ICompilationEvent;