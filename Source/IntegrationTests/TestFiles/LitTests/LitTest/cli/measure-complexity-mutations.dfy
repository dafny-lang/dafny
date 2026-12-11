// RUN: %baredafny measure-complexity --show-snippets false --use-basename-for-filename --mutations 3 --worst-amount 2 "%s" > %t
// RUN: %exits-with 4 %baredafny measure-complexity --show-snippets false --use-basename-for-filename --mutations 3 --worst-amount 2 --max-resource-deviation 0 "%s" >> %t
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: 0 of 2 symbols verified with some of the 3 mutations but not with others
// CHECK: The 2 symbols with the highest relative standard deviation of their resource count:
// CHECK: measure-complexity-mutations.dfy\(\d+,\d+\): .*: mean \d+, relative standard deviation \d+\.\d%
// CHECK: measure-complexity-mutations.dfy\(\d+,\d+\): .*: mean \d+, relative standard deviation \d+\.\d%
// CHECK: 0 of 2 symbols verified with some of the 3 mutations but not with others
// CHECK: Error: the resource count of .* varies too much between mutations: its relative standard deviation is \d+\.\d%, above the limit of 0% set by --max-resource-deviation

function Sum(s: seq<int>): int {
  if |s| == 0 then 0 else s[0] + Sum(s[1..])
}

lemma SumAppend(a: seq<int>, b: seq<int>)
  ensures Sum(a + b) == Sum(a) + Sum(b)
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[1..] == a[1..] + b;
    SumAppend(a[1..], b);
  }
}
