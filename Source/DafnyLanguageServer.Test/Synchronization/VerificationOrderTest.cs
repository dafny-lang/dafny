using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Threading.Tasks;
using Microsoft.Dafny.LanguageServer.IntegrationTest.Extensions;
using Microsoft.Dafny.LanguageServer.IntegrationTest.Util;
using Microsoft.Dafny.LanguageServer.Workspace;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;
using Xunit;

namespace Microsoft.Dafny.LanguageServer.IntegrationTest.Synchronization;

[Collection("Sequential Collection")]
public class VerificationOrderTest : ClientBasedLanguageServerTest {

  [Fact]
  public async Task VerificationOrderStaysCorrectAfterMigrationOfSymbolHeaders() {
    await SetUp(options => {
      options.Set(BoogieOptionBag.Cores, 1U);
      options.Set(ProjectManager.Verification, VerifyOnMode.ChangeProject);
    });

    var sourceA = @"
method Foo() {
  assert false;
}
".TrimStart();

    var document = await CreateOpenAndWaitForResolve(sourceA, "MigrationOfRecentlyRelatedChanges.dfy");

    await WaitUntilCompletedForUris(1, CancellationToken);
    verificationStatusReceiver.ClearHistory();

    ApplyChange(ref document, new Range(3, 0, 3, 0), "method GetsPriority() { assert false; }\n");
    await WaitUntilAllStatusAreCompleted(document);
    AssertFirstFinishedVerifiableIs(new Range(3, 7, 3, 19));
    ApplyChange(ref document, new Range(0, 0, 0, 0), "//comment before assert false\n");

    await WaitUntilAllStatusAreCompleted(document);
    AssertFirstFinishedVerifiableIs(new Range(4, 7, 4, 19));

    void AssertFirstFinishedVerifiableIs(Range expectedRange) {
      var nonMigratedResults = verificationStatusReceiver.History.
        SkipWhile(h => h.NamedVerifiables.All(s => s.Status >= PublishedVerificationStatus.Error));
      var firstErrorStatus = nonMigratedResults.First(h => h.Uri == document.Uri && h.NamedVerifiables.Any(v => v.Status == PublishedVerificationStatus.Error));
      var errorRange = firstErrorStatus.NamedVerifiables.First(v => v.Status == PublishedVerificationStatus.Error);
      Assert.Equal(expectedRange, errorRange.NameRange);
      Assert.Contains(firstErrorStatus.NamedVerifiables, v => v.Status != PublishedVerificationStatus.Error);
      verificationStatusReceiver.ClearHistory();
    }
  }

  [Fact]
  public async Task PriorityAttributeAcceptsAnyInteger() {
    await SetUp(options => {
      options.Set(BoogieOptionBag.Cores, 1U);
      options.Set(ProjectManager.Verification, VerifyOnMode.ChangeProject);
    });

    var source = @"
method {:priority 2147483647} Second() {
  assert false;
}
method {:priority 99999999999} First() {
  assert false;
}
".TrimStart();

    var document = await CreateOpenAndWaitForResolve(source, "PriorityAttributeAcceptsAnyInteger.dfy");
    await WaitUntilAllStatusAreCompleted(document);
    var firstErrorStatus = verificationStatusReceiver.History.First(h =>
      h.NamedVerifiables.Any(v => v.Status == PublishedVerificationStatus.Error));
    var error = firstErrorStatus.NamedVerifiables.First(v => v.Status == PublishedVerificationStatus.Error);
    Assert.Equal(new Range(3, 31, 3, 36), error.NameRange);
  }

  [Fact]
  public async Task VerificationPriorityBasedOnChangesWorksWithMultipleFiles() {
    await SetUp(options => {
      options.Set(BoogieOptionBag.Cores, 1U);
      options.Set(ProjectManager.Verification, VerifyOnMode.ChangeProject);
    });

    var sourceA = @"
method Foo() {
  assert false;
}
".TrimStart();

    var sourceB = @"
method Bar() {
  assert false;
}
".TrimStart();

    var directory = Path.GetRandomFileName();
    await CreateOpenAndWaitForResolve("", Path.Combine(directory, DafnyProject.FileName));
    var firstFile = await CreateOpenAndWaitForResolve(sourceA, Path.Combine(directory, "firstFile.dfy"));
    var secondFile = await CreateOpenAndWaitForResolve(sourceB, Path.Combine(directory, "secondFile.dfy"));

    await WaitUntilCompletedForUris(2, CancellationToken);

    ApplyChange(ref firstFile, new Range(3, 0, 3, 0), "method GetsPriority() { assert false; }\n");
    var history2 = await WaitUntilCompletedForUris(2, CancellationToken);
    AssertExpectedOrderForFirstFile(history2);
    /*
     * This change is chosen so that without a Uri check, it would incorrectly migrate the previously made change (in a different file!)
     * so it wouldn't map to a GetsPriority any more and change the verification order
     */
    ApplyChange(ref secondFile, new Range(1, 0, 1, 0), "  //comment before assert false\n");

    var history3 = await WaitUntilCompletedForUris(2, CancellationToken);

    AssertExpectedOrderForFirstFile(history3);
    Assert.Equal(firstFile.Uri.ToUri(), history3[^1].Uri);

    void AssertExpectedOrderForFirstFile(IList<FileVerificationStatus> history) {
      var firstErrorStatus = history.First(h =>
        h.Uri == firstFile.Uri && h.NamedVerifiables.Any(v => v.Status == PublishedVerificationStatus.Error));
      var errorRange = firstErrorStatus.NamedVerifiables.First(v => v.Status == PublishedVerificationStatus.Error);
      Assert.Equal(new Range(3, 7, 3, 19), errorRange.NameRange);
      Assert.Contains(firstErrorStatus.NamedVerifiables, v => v.Status != PublishedVerificationStatus.Error);
    }
  }

  public VerificationOrderTest(ITestOutputHelper output) : base(output) {
  }
}