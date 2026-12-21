using DafnyCore.Generic;
using DafnyCore.Options;
using Tomlyn;

namespace DafnyCore.Test;

public class TranslationRecordTest {
  // Other Dafny releases read this text, and Scripts/bump_version_number.js edits the checked-in records in place.
  [Fact]
  public void Format() {
    var record = new TranslationRecord {
      FileFormatVersion = "1.0",
      DafnyVersion = "4.11.1.0",
      OptionsByModule = new() {
        ["Foo"] = TomlUtil.RecordedOptions(new Dictionary<string, object?> {
          { "go-module-name", "GoModule1" },
          { "legacy-module-names", false },
          { "outer-module", null },
        }),
        ["Some.Nested.Module"] = TomlUtil.RecordedOptions(new Dictionary<string, object?> {
          { "python-module-name", "SomeNestedModule" },
        }),
      }
    };
    var writer = new StringWriter();
    record.Write(writer);
    Assert.Equal("""
      file_format_version = "1.0"
      dafny_version = "4.11.1.0"
      [options_by_module.Foo]
      go-module-name = "GoModule1"
      legacy-module-names = false
      [options_by_module."Some.Nested.Module"]
      python-module-name = "SomeNestedModule"

      """.ReplaceLineEndings("\n"), writer.ToString());
  }

  private const string MinimalRecord = "file_format_version = \"1.0\"\ndafny_version = \"4.11.1.0\"\n[options_by_module]\n";

  [Theory]
  [InlineData("file_format_version = \"1.0\"\n")]
  [InlineData("dafny_version = \"4.11.1.0\"\n")]
  [InlineData("[options_by_module]\n")]
  public void MissingEntries(string entry) {
    TomlUtil.Read<TranslationRecord>(MinimalRecord);
    Assert.Throws<TomlException>(() => TomlUtil.Read<TranslationRecord>(MinimalRecord.Replace(entry, "")));
  }
}
