// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class Bank { }

trait Account {
  var bank: Bank
}

function GetBank(a: Account): Bank reads a { a.bank }
function GetBankField(a: Account): Bank reads a`bank { a.bank }
function CountAll(f: () -> set<Account>): int reads f { 0 }
method SetBank(a: Account, b: Bank) modifies a { a.bank := b; }
method ModifyAll(s: multiset<Account>) modifies s { }
twostate predicate Unchanged(a: Account) { unchanged(a) }
twostate predicate Fresh(a: Account) { fresh(a) }
twostate predicate AllFresh(s: set<Account>) { fresh(s) }

// A reads clause takes a function only if it returns a collection, so `extends object` would not help
function Apply(f: () ~> Account): int reads f { 0 }
