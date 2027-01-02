// RUN: %resolve "%s"

// Resolving Deep takes time exponential in its nesting if the check of a type argument of Opt looks at it both directly
// and through the right-hand side of Opt.

type Opt<X(0)> = x: X | true
datatype Deep = A(o: Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<Opt<int>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>)
