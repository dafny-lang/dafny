// RUN: %exits-with 4 %verify --standard-libraries:true "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

import Std.Ordinal

lemma PlusDefinitionIsNotFalse()
  ensures false
{
  Ordinal.PlusDefinition(1, 0);
}

lemma TimesIncreasingOnLeftIsNotFalse()
  ensures false
{
  Ordinal.TimesIncreasingOnLeft(1, 1, 1);
}
