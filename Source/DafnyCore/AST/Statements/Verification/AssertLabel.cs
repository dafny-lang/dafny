namespace Dafny;

using Boogie = Microsoft.Boogie;

public class AssertLabel : Label {

  [FilledInDuringTranslation]
  public Boogie.Expr? E;

  public AssertLabel(IOrigin tok, string name)
    : base(tok, name) {
  }
}