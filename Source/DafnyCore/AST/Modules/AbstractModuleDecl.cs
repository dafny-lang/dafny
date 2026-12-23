using System.Collections.Generic;
using System.Diagnostics.Contracts;

namespace Microsoft.Dafny;

/// <summary>
/// Represents "module name as path [ = compilePath];", where name is a identifier and path is a possibly qualified name.
/// Used to be called ModuleFacadeDecl -- renamed to be like LiteralModuleDecl, AliasModuleDecl
/// </summary>
public class AbstractModuleDecl : ModuleDecl, ICanFormat {
  public ModuleQualifiedId QId;
  public List<IOrigin> Exports; // list of exports sets
  public ModuleDecl? CompileRoot;
  public ModuleSignature OriginalSignature = null!;

  public AbstractModuleDecl(Cloner cloner, AbstractModuleDecl original, ModuleDefinition enclosingModule)
    : base(cloner, original, enclosingModule) {
    Exports = original.Exports;
    QId = new ModuleQualifiedId(cloner, original.QId);
    Opened = original.Opened;
  }

  [SyntaxConstructor]
  public AbstractModuleDecl(DafnyOptions options, IOrigin origin, ModuleQualifiedId qId, Name nameNode,
    Attributes? attributes, ModuleDefinition? enclosingModuleDefinition, bool opened, List<IOrigin> exports)
    : base(options, origin, nameNode, attributes, enclosingModuleDefinition) {
    Contract.Requires(qId.Path.Count > 0);

    QId = qId;
    Exports = exports;
    Opened = opened;
  }

  public override bool Opened { get; }

  public override object Dereference() { return this; }
  public bool SetIndent(int indentBefore, TokenNewIndentCollector formatter) {
    foreach (var token in OwnedTokens) {
      switch (token.val) {
        case "import": {
            formatter.SetOpeningIndentedRegion(token, indentBefore);
            break;
          }
        case ":": {
            break;
          }
      }
    }

    return true;
  }
}