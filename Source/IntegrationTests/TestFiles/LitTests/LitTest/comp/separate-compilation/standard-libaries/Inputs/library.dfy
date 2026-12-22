module UsesWrappers {

  import opened Std.Wrappers

  function SafeDiv(a: int, b: int): Option<int> {
    if b == 0 then None else Some(a/b)
  }
}

module UsesFileIO {

  import Std.FileIO

  method CanReadEmptyPath() returns (ok: bool) {
    var result := FileIO.ReadBytesFromFile("");
    return result.Success?;
  }
}
