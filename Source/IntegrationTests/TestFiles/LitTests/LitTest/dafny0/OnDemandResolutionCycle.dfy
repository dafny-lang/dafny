// RUN: %exits-with 2 %verify --type-system-refresh "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

type A = x | x == a // error: cycle
const a: A := 2

type B = x | x == FB() // error: cycle
const b := FB()
function FB(): B

const c0 := c1 // error: cycle
const c1 := c0

newtype D = x | x == d // error: cycle
const d: D := 2

newtype E = x | x == FE() // error: cycle
const e := FE()
function FE(): E

newtype F = x | x == f()
function f(): F

const g := g // error: cycle

datatype H = H0(n: HN) | H1(m: int)
newtype HN = x | x < H.H1(5).m // error: cycle

datatype I = I(n: IN)
newtype IN = x | x < 5 && forall i: I :: i.I? // error: cycle

function FJ(a: J, b: int): int { 0 } // error: cycle
type J = x | FJ(x, 0) == 0

greatest predicate PK(a: K) { true } // error: cycle
type K = x | PK#[3](x)

greatest lemma LL(a: L) { } // error: cycle
type L = x | (LL#[3](x); true)

// the signature of a prefix predicate or lemma is resolved on demand, with that of its extreme predicate or lemma
type M = x | CM.P#[3](x) && (CM.L#[3](x); true)
class CM {
  static greatest predicate P(a: int) { true }
  static least lemma L(a: int) { }
}
