namespace Microsoft.Dafny;

public class CoverageSpan {

  public readonly TokenRange Span;
  public readonly CoverageLabel Label;

  public CoverageSpan(TokenRange span, CoverageLabel label) {
    Span = span;
    Label = label;
  }
}