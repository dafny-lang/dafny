// RUN: %testDafnyForEachCompiler "%s"

function Identity(c: char): char { c }

method Main() {
  assert '\U{E001}' as int == 0xE001;
  var b1 := exists c: char {:trigger Identity(c)} :: c as int == 0xE001;
  assert Identity('\U{E001}') as int == 0xE001;
  assert b1;
  expect b1;

  assert '\U{1F600}' as int == 0x1F600;
  var b2 := exists c: char {:trigger Identity(c)} :: c as int == 0x1F600;
  assert Identity('\U{1F600}') as int == 0x1F600;
  assert b2;
  expect b2;

  var b3 := forall c: char {:trigger Identity(c)} :: c as int != 0xF000;
  assert Identity('\U{F000}') as int == 0xF000;
  assert !b3;
  expect !b3;

  var s := set c: char {:trigger Identity(c)} | 0xE000 <= c as int < 0xE003;
  assert Identity('\U{E000}') in s && Identity('\U{E001}') in s && Identity('\U{E002}') in s;
  assert s == {'\U{E000}', '\U{E001}', '\U{E002}'};
  expect |s| == 3;
  expect '\U{E000}' in s && '\U{E001}' in s && '\U{E002}' in s;

  var b4 := exists c: char {:trigger Identity(c)} :: c as int == 0xE0001;
  assert Identity('\U{E0001}') as int == 0xE0001;
  assert b4;
  expect b4;
}
