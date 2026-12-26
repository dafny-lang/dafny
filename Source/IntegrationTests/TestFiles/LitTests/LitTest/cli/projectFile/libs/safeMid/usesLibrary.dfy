// RUN: %resolve "%S/dfyconfig.toml" --allow-warnings > "%t"
// RUN: %diff "%s.expect" "%t"

module Consumer {

  import opened Wrappers

  function MaybeInt(): Option<int> {
    Some(42)
  }

  // Resolves only if this file keeps its project's function syntax when projectAsLibrary.dfy passes --function-syntax 3.
  const C := MaybeInt()
}