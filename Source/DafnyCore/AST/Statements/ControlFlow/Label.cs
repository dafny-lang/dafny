namespace Microsoft.Dafny;

public class Label {
  public IOrigin Tok;
  public string? Name;
  string? uniqueId = null;

  public string AssignUniqueId(FreshIdGenerator idGen) {
    if (uniqueId == null) {
      uniqueId = idGen.FreshNumericId("label");
    }
    return uniqueId;
  }
  [SyntaxConstructor]
  public Label(IOrigin tok, string name) {
    Tok = tok;
    Name = name;
  }

  internal Label(IOrigin tok) {
    Tok = tok;
  }
}