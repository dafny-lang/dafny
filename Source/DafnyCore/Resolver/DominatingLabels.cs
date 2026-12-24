using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// The labels of the statements that dominate the one being resolved. A break skips the labels declared after it, so
/// after a statement, only the labels that were in scope at the first break out of it stay in scope.
/// </summary>
class DominatingLabels(DafnyOptions options) : Scope<Label>(options) {
  private readonly Dictionary<Statement, int> countBefore = new();
  private readonly Dictionary<Statement, HashSet<Label>> labelsAtFirstBreak = new();

  public void Enter(Statement statement) {
    countBefore[statement] = Count;
  }

  public void BreakOutOf(Statement target) {
    labelsAtFirstBreak.TryAdd(target, ThingsAfter(countBefore[target]).ToHashSet());
  }

  public void Leave(Statement statement) {
    countBefore.Remove(statement, out var count);
    if (labelsAtFirstBreak.Remove(statement, out var labels)) {
      RemoveAfter(count, label => !labels.Contains(label));
    }
  }
}
