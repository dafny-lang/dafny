using System.Collections.Generic;
using System.IO;

namespace Microsoft.Dafny {
  public class FileSyntax : ICanRender {
    public readonly string Filename;

    public FileSyntax(string filename) {
      Filename = filename;
      Tree = new ConcreteSyntaxTree();
    }

    public ConcreteSyntaxTree Tree { get; }

    public void Render(TextWriter writer, int indentation, WriterState writerState, Queue<FileSyntax> files, int indentSize = 2) {
      files.Enqueue(this);
    }
  }
}