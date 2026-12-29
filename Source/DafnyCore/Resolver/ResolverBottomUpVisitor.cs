namespace Microsoft.Dafny;

class ResolverBottomUpVisitor : BottomUpVisitor {
  protected ModuleResolver resolver;
  public ResolverBottomUpVisitor(ModuleResolver resolver) {
    this.resolver = resolver;
  }
}