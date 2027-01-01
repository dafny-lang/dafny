package Ext

import _dafny "dafny"

type String struct{ get func() (_dafny.Int, String) }
type CompanionStruct_String_ struct{}

var Companion_String_ = CompanionStruct_String_{}

func (CompanionStruct_String_) Lazy_String_(f func() String) String {
	return String{func() (_dafny.Int, String) { return f().get() }}
}
func (CompanionStruct_String_) Create_More_(head _dafny.Int, tail String) String {
	return String{func() (_dafny.Int, String) { return head, tail }}
}
func (s String) Dtor_head() _dafny.Int { head, _ := s.get(); return head }
