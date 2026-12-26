using System.Collections.Generic;
using System.Threading.Tasks;
using Xunit;
using Xunit.Sdk;
using Xunit.v3;

namespace XUnitExtensions {
  public class FileTheoryDiscoverer : TheoryDiscoverer {

    public override ValueTask<IReadOnlyCollection<IXunitTestCase>> Discover(ITestFrameworkDiscoveryOptions discoveryOptions,
      IXunitTestMethod testMethod, IFactAttribute factAttribute) {
      // This discoverer requires pre-enumeration in order to assign a collection to each test case.
      discoveryOptions.SetValue("xunit.discovery.PreEnumerateTheories", true);
      return base.Discover(discoveryOptions, testMethod, factAttribute);
    }

    protected override async ValueTask<IReadOnlyCollection<IXunitTestCase>> CreateTestCasesForDataRow(
      ITestFrameworkDiscoveryOptions discoveryOptions, IXunitTestMethod testMethod, ITheoryAttribute theoryAttribute,
      ITheoryDataRow dataRow, object?[] testMethodArguments, string? index) {
      if (dataRow is not FileTheoryDataRow fileRow) {
        return await base.CreateTestCasesForDataRow(discoveryOptions, testMethod, theoryAttribute, dataRow, testMethodArguments, index);
      }

      // A test collection of its own lets the row run in parallel with the other rows,
      // and TestCollectionShardFilter shard it on its own.
      var collection = testMethod.TestClass.TestCollection;
      var rowCollection = new XunitTestCollection(collection.TestAssembly, collection.CollectionDefinition,
        collection.DisableParallelization, "Test collection for " + fileRow.TestDisplayName + index);
      var rowMethod = new XunitTestMethod(new XunitTestClass(testMethod.TestClass.Class, rowCollection),
        testMethod.Method, testMethod.TestMethodArguments);
      var testCases = await base.CreateTestCasesForDataRow(discoveryOptions, rowMethod, theoryAttribute, dataRow,
        testMethodArguments, index);
      foreach (XunitTestCase testCase in testCases) {
        testCase.SourceFilePath = fileRow.FilePath;
        testCase.SourceLineNumber = null;
      }
      return testCases;
    }
  }
}
