using Xunit;

namespace XUnitExtensions {
  public class FileTheoryDataRow(string filePath) : TheoryDataRowBase {
    public string FilePath => filePath;

    protected override object?[] GetData() => [filePath];
  }
}
