#nullable enable
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Microsoft.Extensions.FileSystemGlobbing.Abstractions;

namespace Microsoft.Dafny.LanguageServer.Workspace;

/// <summary>
/// Merges multiple filesystems into a combined one.
/// The order in which the filesystems are given matters,
/// when multiple filesystem contain the same file, the first containing filesystem returns it.
/// </summary>
public class CombinedDirectoryInfo : DirectoryInfoBase {
  public DirectoryInfoBase[] Parts { get; }

  public CombinedDirectoryInfo(DirectoryInfoBase[] parts) {
    this.Parts = parts;
  }

  public override string Name => Parts[0].Name;
  public override string FullName => Parts[0].FullName;

  public override DirectoryInfoBase? ParentDirectory => Combine(Parts.Select(part => part.ParentDirectory));

  private static DirectoryInfoBase? Combine(IEnumerable<DirectoryInfoBase?> directories) {
    var present = directories.OfType<DirectoryInfoBase>().ToArray();
    return present.Length == 0 ? null : new CombinedDirectoryInfo(present);
  }

  public override IEnumerable<FileSystemInfoBase> EnumerateFileSystemInfos() {
    return Parts.SelectMany(part => part.EnumerateFileSystemInfos()).GroupBy(f => f.FullName).SelectMany(g => {
      // Just like when reading file contents, give priority to the earlier Parts.
      var first = g.First();
      if (first is FileInfoBase) {
        // Files can not be combined
        return new[] { first };
      }

      // First is a directory, combine all directories
      var directories = g.OfType<DirectoryInfoBase>().ToArray();
      if (directories.Length == 1) {
        return new[] { directories[0] };
      }
      return new[] { new CombinedDirectoryInfo(directories) };
    });
  }

  public override DirectoryInfoBase? GetDirectory(string path) {
    return Combine(Parts.Select(part => part.GetDirectory(path)));
  }

  // Parts are asked in order, and an on-disk part returns a file even if it does not exist.
  public override FileInfoBase? GetFile(string path) {
    Exception? lastException = null;
    foreach (var part in Parts) {
      try {
        if (part.GetFile(path) is { } file) {
          return file;
        }
      } catch (IOException e) {
        lastException = e;
      }
    }

    return lastException == null ? null : throw lastException;
  }
}