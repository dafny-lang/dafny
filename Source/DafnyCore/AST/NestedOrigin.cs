using System;

namespace Microsoft.Dafny;

public class NestedOrigin : OriginWrapper {
  public NestedOrigin(IOrigin outer, IOrigin inner) : this(outer, inner, null) {
  }

  public NestedOrigin(IOrigin outer, IOrigin inner, string? message)
    : base(outer) {
    Inner = inner;
    this.Message = message;
  }
  public IOrigin Outer { get { return WrappedOrigin; } }
  public readonly IOrigin Inner;
  // Null for an origin made without a message. Left oblivious because CreateDiagnosticRelatedInformationFor passes it on
  // as a message part, which is not nullable.
#nullable disable
  public readonly string Message;
#nullable restore
}