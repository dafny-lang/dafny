using System;
using System.Diagnostics.CodeAnalysis;
using Xunit;
using Xunit.Sdk;

namespace Microsoft.Dafny.LanguageServer.IntegrationTest.Util;

/// <summary>
/// Asserts whose failure reports the given message instead of xUnit.net's.
/// </summary>
public static class AssertM {
  public static void Equal<T>(T expected, T actual, string userMessage) =>
    WithMessage(userMessage, () => Assert.Equal(expected, actual));

  public static void NotNull([NotNull] object? @object, string userMessage) {
    if (@object is null) {
      throw new XunitException(userMessage);
    }
  }

  public static void Same(object expected, object actual, string userMessage) =>
    WithMessage(userMessage, () => Assert.Same(expected, actual));

  private static void WithMessage(string userMessage, Action assert) {
    try {
      assert();
    } catch (XunitException e) {
      throw new XunitException(userMessage, e.InnerException);
    }
  }
}
