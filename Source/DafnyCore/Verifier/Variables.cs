#nullable disable
using Microsoft.Boogie;

namespace Dafny;

public class Variables : OrderedDictionary<string, Variable> {
  public Variables() : base(v => v.Name) {
  }

}