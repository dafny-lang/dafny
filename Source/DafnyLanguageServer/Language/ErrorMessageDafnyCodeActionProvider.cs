using System.Collections.Generic;
using System.Linq;
using Dafny.LanguageServer.Handlers;
using Dafny.LanguageServer.Plugins;
using Dafny.LanguageServer.Util;
using Dafny.LanguageServer.Workspace;
using Microsoft.Extensions.Logging;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;
using Range = OmniSharp.Extensions.LanguageServer.Protocol.Models.Range;

namespace Dafny.LanguageServer;

public class ErrorMessageDafnyCodeActionProvider : DiagnosticDafnyCodeActionProvider {

  protected override IEnumerable<DafnyCodeAction>? GetDafnyCodeActions(IDafnyCodeActionInput input,
    Diagnostic diagnostic, Range selection) {
    if (diagnostic.Code is not { IsString: true }) {
      return [];
    }
    var actionSigs = ErrorRegistry.GetAction(diagnostic.Code.Value.String);
    var actions = new List<DafnyCodeAction>();
    if (actionSigs != null) {
      var range = FindTokenRangeFromLspRange(input, diagnostic.Range, false);
      if (range == null) {
        return actions;
      }
      foreach (var sig in actionSigs) {
        var dafnyActions = sig(range);
        actions.AddRange(dafnyActions.Select(dafnyAction => new InstantDafnyCodeAction(dafnyAction.Title, new[] { diagnostic }, dafnyAction.Edits)));
      }
    }
    return actions;
  }

  public ErrorMessageDafnyCodeActionProvider(ILogger<DafnyCodeActionHandler> logger) : base(logger) {
  }
}