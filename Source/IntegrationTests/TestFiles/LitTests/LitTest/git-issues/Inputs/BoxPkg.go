package BoxPkg

import (
	_dafny "dafny"
)

type Box struct {
	dummy byte
}

func TwoBoxes() _dafny.Set {
	return _dafny.SetOf(&Box{}, &Box{})
}

type Cell struct {
	dummy byte
}

func MakeCell() interface{} {
	return &Cell{}
}

type Value struct {
	b bool
}

func MakeValue(b bool) *Value {
	return &Value{b}
}
