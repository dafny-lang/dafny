#nullable disable
using System;
using System.CommandLine;

namespace Dafny;

using Boogie = Microsoft.Boogie;

public record LegacyUiForOption(Option Option, Action<Boogie.CommandLineParseState, DafnyOptions> Parse,
  string Category, string Name, string Description, string ArgumentName, object DefaultValue);
