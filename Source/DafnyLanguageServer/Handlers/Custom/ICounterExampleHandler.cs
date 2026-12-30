using OmniSharp.Extensions.JsonRpc;

namespace Dafny.LanguageServer.Handlers.Custom {
  [Parallel]
  [Method(DafnyRequestNames.CounterExample, Direction.ClientToServer)]
  public interface ICounterExampleHandler : IJsonRpcRequestHandler<CounterExampleParams, CounterExampleList> {
  }
}
