namespace Dafny;

public class Label {
  public IOrigin Tok;
  public string? Name;
  string? uniqueId = null;

  // the compilers use the label's first id, the verifier's if verification ran first
  public string AssignUniqueId(CodeGenIdGenerator idGen) {
    if (uniqueId == null) {
      uniqueId = idGen.FreshNumericId("label");
    }
    return uniqueId;
  }

  public string AssignUniqueId(VerificationIdGenerator idGen) {
    var id = idGen.LabelId(this);
    uniqueId ??= id;
    return id;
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