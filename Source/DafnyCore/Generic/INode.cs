using System.Collections.Generic;

namespace Dafny;

public interface INode {
  bool SingleFileToken { get; }
  public TokenRange EntireRange { get; }

  public Token StartToken => EntireRange.StartToken;
  public Token EndToken => EntireRange.EndToken;

  public TokenRange ReportingRange => Origin.ReportingRange;

  IEnumerable<Token> OwnedTokens { get; }
  IOrigin Origin { get; }
  IEnumerable<INode> Children { get; }
  IEnumerable<INode> PreResolveChildren { get; }
}