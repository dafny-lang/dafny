#nullable disable
using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.CommandLine;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using DafnyCore.Options;
using Microsoft.Dafny;

namespace DafnyCore;

public class Snippets {
  public static readonly Option<bool> ShowSnippets = new("--show-snippets") {
    Description = "Show a source code snippet for each Dafny message.",
    DefaultValueFactory = _ => true
  };

  internal static void RegisterOptions() {
    OptionRegistry.RegisterOption(ShowSnippets, OptionScope.Cli);
  }

  public static void WriteSourceCodeSnippet(DafnyOptions options, TokenRange range, TextWriter tw) {
    var start = range.StartToken;
    var end = range.EndToken;
    string line = range.Uri == null ? null : GetFileLine(options, range.Uri, start.line - 1);
    if (line == null) {
      return;
    }

    string lineNumber = start.line.ToString();
    string lineNumberSpaces = new string(' ', lineNumber.Length);
    string columnSpaces = new string(' ', start.col - 1);
    var lineStartPos = start.pos - start.col + 1;
    var lineEndPos = lineStartPos + line.Length;

    var tokEndPos = end.pos + end.val.Length;

    var underlineLength = Math.Max(1, Math.Min(tokEndPos - start.pos, lineEndPos - start.pos));
    string underline = new string('^', underlineLength);
    tw.WriteLine($"{lineNumberSpaces} |");
    tw.WriteLine($"{lineNumber} | {line}");
    tw.WriteLine($"{lineNumberSpaces} | {columnSpaces}{underline}");
    tw.WriteLine("");
  }

  /// <summary>
  /// Lets snippets of these files read them as Dafny does, which for a .doo file gives its program.
  /// </summary>
  internal static void RememberFiles(DafnyOptions options, IEnumerable<DafnyFile> files) {
    if (!options.Get(ShowSnippets)) {
      return;
    }
    var rememberedFiles = RememberedFiles.GetOrCreateValue(options);
    foreach (var file in files) {
      rememberedFiles[file.Uri] = file;
    }
  }

  private static string GetFileLine(DafnyOptions options, Uri uri, int lineIndex) {
    var fsCache = FsCaches.GetOrCreateValue(options)!;
    List<string> lines = fsCache.GetOrAdd(uri, key => {
      try {
        // Note: Unless Dafny parsed the file from memory, as it does a .doo file, this is not guaranteed to be the text
        // Dafny parsed.
        var file = RememberedFiles.GetOrCreateValue(options).GetValueOrDefault(uri) ??
                   DafnyFile.HandleDafnyFile(OnDiskFileSystem.Instance, new ErrorReporterSink(options), options, uri, Token.NoToken);
        using var reader = file.GetContent().Reader;
        lines = Util.Lines(reader).ToList();
      } catch (Exception) {
        lines = [];
      }
      return lines;
    });
    if (0 <= lineIndex && lineIndex < lines.Count) {
      return lines[lineIndex];
    }
    return null;
  }

  private static readonly ConditionalWeakTable<DafnyOptions, ConcurrentDictionary<Uri, DafnyFile>> RememberedFiles = new();
  private static readonly ConditionalWeakTable<DafnyOptions, ConcurrentDictionary<Uri, List<string>>> FsCaches = new();
}