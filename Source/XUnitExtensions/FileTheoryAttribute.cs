using System;
using System.Runtime.CompilerServices;
using Xunit;
using Xunit.v3;

namespace XUnitExtensions {
  [AttributeUsage(AttributeTargets.Method)]
  [XunitTestCaseDiscoverer(typeof(FileTheoryDiscoverer))]
  public class FileTheoryAttribute(
    [CallerFilePath] string? sourceFilePath = null,
    [CallerLineNumber] int sourceLineNumber = -1)
    : TheoryAttribute(sourceFilePath, sourceLineNumber) {
  }
}
