// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

#nullable disable
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using System.Threading.Tasks;
using DafnyCore.Test;
using Microsoft.Dafny;
using Xunit;

namespace DafnyTestGeneration.Test {
  public class TestNames : Setup {
    private readonly TextWriter output;

    public TestNames(ITestOutputHelper output) {
      this.output = new WriterFromOutputHelper(output);
    }

    /// The names of the generated tests depend on the program only, not on what ran before in the process.
    [Fact]
    public async Task SecondRunNamesItsTestsLikeTheFirst() {
      var source = @"
module M {
  method {:testEntry} Abs(x: int) returns (r: int) {
    if x < 0 {
      r := -x;
    } else {
      r := x;
    }
  }
}
".TrimStart();
      var first = await TestMethodNames(source);
      var second = await TestMethodNames(source);
      Assert.NotEmpty(first);
      Assert.Equal(first, second);
    }

    private async Task<List<string>> TestMethodNames(string source) {
      var options = GetDafnyOptions(new List<Action<DafnyOptions>>(), output);
      var program = await Parse(new BatchErrorReporter(options), source, false);
      var methods = await GetTestMethodsForProgram(program);
      return methods.Select(method => Regex.Match(method.ToString(), @"method \{:test\} (\w+)\(").Groups[1].Value)
        .Order().ToList();
    }
  }
}
