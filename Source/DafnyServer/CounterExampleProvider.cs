// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.Serialization;
using System.Text.RegularExpressions;
using Microsoft.Boogie;
using Microsoft.Dafny;

namespace DafnyServer {
  public static class CounterExampleProvider {
    public static CounterExample LoadCounterModel(DafnyOptions options, IEnumerable<Model> models) {
      try {
        return ConvertModels(models.Select(model => new DafnyModel(model, options)));
      } catch (Exception) {
        return new CounterExample();
      }
    }

    private static CounterExample ConvertModels(IEnumerable<DafnyModel> specificModels) {
      foreach (var dafnyModel in specificModels) {
        dafnyModel.AssignConcretePrimitiveValues();
        var counterExample = new CounterExample();
        foreach (var state in dafnyModel.States) {
          if (state == null) {
            continue;
          }

          var counterExampleState = new CounterExampleState {
            Name = state.FullStateName
          };
          AddLineInformation(counterExampleState, state.FullStateName);

          foreach (var (name, value) in VariableValues(state)) {
            counterExampleState.Variables.Add(new CounterExampleVariable {
              Name = name,
              Value = value,
              // Kept for compatibility
              CanonicalName = value
            });
          }
          var index = counterExample.States.FindIndex(c => c.Column == counterExampleState.Column && c.Line == counterExampleState.Line);
          if (index != -1) {
            counterExample.States[index] = counterExampleState;
          } else {
            counterExample.States.Add(counterExampleState);
          }
        }
        return counterExample;
      }

      return new CounterExample();
    }

    /// <summary>
    /// The state's variables, each with its value as a Dafny expression that refers to no variable, or "?" if the
    /// state's constraints define none.
    /// </summary>
    private static IEnumerable<(string Name, string Value)> VariableValues(PartialState state) {
      var constraints = state.ExpandedVariableSet().SelectMany(value => value.Constraints).Distinct().ToList();
      var definitions = new Dictionary<PartialValue, Expression>();
      Constraint.ResolveAndOrder(definitions, constraints, allowNewIdentifiers: false, prune: true);
      return state.KnownVariableNames
        .SelectMany(entry => entry.Value.Select(name => (name, definitions.GetValueOrDefault(entry.Key)?.ToString() ?? "?")))
        .OrderBy(variable => variable.name, StringComparer.Ordinal);
    }

    private static void AddLineInformation(CounterExampleState state, string stateCapturedStateName) {
      if ("<initial>".Equals(stateCapturedStateName)) {
        state.Line = 0;
        state.Column = 0;
        return;
      }

      var regex = ".*?(dfy)(\\()(\\d+)(,)(\\d+)(\\))";
      var r = new Regex(regex, RegexOptions.IgnoreCase | RegexOptions.Singleline);
      var m = r.Match(stateCapturedStateName);
      if (m.Success) {
        var lineStr = m.Groups[3].ToString();
        state.Line = int.Parse(lineStr);
        var columnStr = m.Groups[5].ToString();
        state.Column = int.Parse(columnStr);
      }
    }

    [Serializable]
    [DataContract]
    public class CounterExample {
      [DataMember]
      public List<CounterExampleState> States { get; set; }

      public CounterExample() {
        States = [];
      }
    }

    [Serializable]
    [DataContract]
    public class CounterExampleState {
      [DataMember]
      public List<CounterExampleVariable> Variables { get; set; }
      [DataMember]
      public required string Name { get; set; }
      [DataMember]
      public int Line { get; set; }
      [DataMember]
      public int Column { get; set; }
      public CounterExampleState() {
        Variables = [];
      }
    }

    [Serializable]
    [DataContract]
    public class CounterExampleVariable {
      [DataMember]
      public required string Name { get; set; }
      [DataMember]
      public string? RealName { get; set; }
      [DataMember]
      public required string Value { get; set; }
      [DataMember]
      public required string CanonicalName { get; set; }
    }
  }


}