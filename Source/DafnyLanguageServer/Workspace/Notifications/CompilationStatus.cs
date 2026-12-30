using Newtonsoft.Json;
using Newtonsoft.Json.Converters;

namespace Dafny.LanguageServer.Workspace.Notifications {
  /// <summary>
  /// Enumeration that identifies that actual compilation status.
  /// </summary>
  [JsonConverter(typeof(StringEnumConverter))]
  public enum CompilationStatus {
    Parsing,
    InternalException,
    ParsingFailed,
    ResolutionStarted,
    ResolutionFailed,
    ResolutionSucceeded
  }
}
