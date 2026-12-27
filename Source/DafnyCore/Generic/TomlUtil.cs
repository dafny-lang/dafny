using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text.Json;
using Microsoft.Dafny;
using Tomlyn;
using Tomlyn.Model;
using Tomlyn.Parsing;
using Tomlyn.Syntax;
using Type = System.Type;

namespace DafnyCore.Generic;

public static class TomlUtil {

  private static readonly JsonNamingPolicy NamingPolicy = JsonNamingPolicy.SnakeCaseLower;
  private static readonly TomlSerializerOptions SerializerOptions = new() {
    PropertyNamingPolicy = NamingPolicy
  };

  /// <summary>
  /// Reads a TOML document into a T, whose properties, in snake_case, are the document's top-level keys.
  /// Throws a TomlException if the text is not valid TOML, has a key that T does not have,
  /// has a value of the wrong type, or lacks the key of a [TomlRequired] property.
  /// </summary>
  public static T Read<T>(string text, Func<string, string>? unknownKeyMessage = null) {
    // TomlSerializer by itself skips keys that T does not have, and does not check every rule of TOML:
    // it merges a table that is defined twice, for example.
    var document = SyntaxParser.ParseStrict(text);

    var propertyTypes = typeof(T).GetProperties(BindingFlags.Public | BindingFlags.Instance)
      .ToDictionary(property => NamingPolicy.ConvertName(property.Name), property => property.PropertyType);
    var errors = new DiagnosticsBag();
    // A header or a dotted key makes its first key a table, or with [[key]] an array of tables,
    // and TomlSerializer gives no position for one that the property cannot hold.
    var keys = document.KeyValues
      .Select(keyValue => (keyValue.Key, Needs: keyValue.Key?.DotKeys.ChildrenCount > 0 ? typeof(IDictionary) : null))
      .Concat(document.Tables.Select(table => (Key: table.Name,
        Needs: table is TableArraySyntax && table.Name?.DotKeys.ChildrenCount == 0
          ? typeof(IEnumerable<IDictionary>)
          : (Type?)typeof(IDictionary))));
    foreach (var (key, needs) in keys) {
      var name = key?.Key switch {
        BareKeySyntax { Key.Text: { } bareName } => bareName,
        StringValueSyntax { Value: { } quotedName } => quotedName,
        _ => throw new InvalidOperationException("ParseStrict returned a key without a name")
      };
      if (!propertyTypes.TryGetValue(name, out var type)) {
        errors.Error(key.Key.Span, unknownKeyMessage?.Invoke(name) ??
                                   $"The property `{name}` was not found on object type {typeof(T).FullName}");
      } else if (needs != null && !type.IsAssignableTo(needs)) {
        errors.Error(key.Key.Span, $"`{name}` cannot be {(needs == typeof(IDictionary) ? "a table" : "an array of tables")}");
      }
    }
    if (errors.HasErrors) {
      throw new TomlException(errors);
    }

    return TomlSerializer.Deserialize<T>(text, SerializerOptions)!;
  }

  public static string Write<T>(T model) {
    return TomlSerializer.Serialize(model, SerializerOptions);
  }

  /// <summary>
  /// The options of a .doo manifest or a translation record, with each value in its TOML form.
  /// An option without a value, null or an empty list, is left out, as earlier Dafny releases did: that is the
  /// default of every option that can have it, and Tomlyn cannot write null.
  /// </summary>
  public static Dictionary<string, object> RecordedOptions(IEnumerable<KeyValuePair<string, object?>> options) {
    var recorded = new Dictionary<string, object>();
    foreach (var option in options) {
      if (TomlValue(option.Value) is { } value and not TomlArray { Count: 0 }) {
        recorded.Add(option.Key, value);
      }
    }
    return recorded;
  }

  // Tomlyn writes an enum as a number, and cannot write a list that is held as an object.
  private static object? TomlValue(object? value) {
    switch (value) {
      case Enum:
        return value.ToString();
      case IEnumerable list and not string:
        var array = new TomlArray();
        foreach (var element in list) {
          array.Add(TomlValue(element));
        }
        return array;
      default:
        return value;
    }
  }

  public static bool TryGetValueFromToml(ErrorReporter reporter, IOrigin origin, string? sourceDir, string tomlPath,
    Type type, object? tomlValue, out object? value) {
    if (tomlValue == null) {
      value = null;
      return false;
    }

    if (type.IsAssignableFrom(typeof(List<string>))) {
      return TryGetListValueFromToml<string>(reporter, origin, sourceDir, tomlPath, (TomlArray)tomlValue, out value);
    }
    if (type.IsAssignableFrom(typeof(List<FileInfo>))) {
      return TryGetListValueFromToml<FileInfo>(reporter, origin, sourceDir, tomlPath, (TomlArray)tomlValue, out value);
    }

    if (tomlValue is string tomlString) {
      if (type == typeof(FileInfo)) {
        // Need to make sure relative paths are interpreted relative to the source of the value,
        // not the current directory.
        var fullPath = sourceDir != null ? Path.GetFullPath(tomlString, sourceDir) : tomlString;
        value = new FileInfo(fullPath);
        return true;
      }

      if (typeof(Enum).IsAssignableFrom(type)) {
        try {
          value = Enum.Parse(type, tomlString);
          return true;
        } catch (ArgumentException) {
          value = null;
          return false;
        }
      }
    }

    if (!type.IsInstanceOfType(tomlValue)) {
      if (type == typeof(string)) {
        value = tomlValue.ToString();
        return true;
      }
      reporter.Error(MessageSource.Project, origin, $"property '{tomlPath}' is of type '{tomlValue.GetType()}' but should be of type '{type}'");
      value = null;
      return false;
    }

    value = tomlValue;
    return true;
  }

  private static bool TryGetListValueFromToml<T>(ErrorReporter reporter, IOrigin origin, string? sourceDir, string tomlPath, TomlArray tomlValue, out object value) {
    var success = true;
    value = tomlValue.Select((e, i) => {
      if (TryGetValueFromToml(reporter, origin, sourceDir, $"{tomlPath}[{i}]", typeof(T), e, out var elementValue)) {
        return (T?)elementValue;
      }
      success = false;
      return default(T);
    }).ToList();
    return success;
  }
}