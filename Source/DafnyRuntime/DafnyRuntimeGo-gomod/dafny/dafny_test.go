package dafny

import (
	"reflect"
	"testing"
)

func TestArraySequence(t *testing.T) {
	arrSeq := MakeArraySequence()
	AssertImplementsSequence(arrSeq, t)
}

func MakeArraySequence() Sequence {
	underlying := &arrayStruct{
		contents: []interface{}{},
		dims:     []int{0},
	}
	arr := GoNativeArray{underlying: underlying}
	arrSeq := New_ArraySequence_()
	arrSeq.Ctor__(arr, false)
	return arrSeq
}

func TestConcatSequence(t *testing.T) {
	left := MakeArraySequence()
	right := MakeArraySequence()

	concatSeq := New_ConcatSequence_()
	concatSeq.Ctor__(left, right)

	AssertImplementsSequence(concatSeq, t)
}

func TestLazySequence(t *testing.T) {
	arrSeq := MakeArraySequence()

	lazySeq := New_LazySequence_()
	lazySeq.Ctor__(arrSeq)

	AssertImplementsSequence(lazySeq, t)
}

// Test byte sequence optimization using arrayForByte wrapper
func TestByteSequenceOptimization(t *testing.T) {
	// Test creating byte sequence from slice
	data := []byte{1, 2, 3, 4, 5}
	seq := SeqOfBytes(data)

	// Verify it implements Sequence interface
	AssertImplementsSequence(seq, t)

	// Verify ToArray returns GoNativeArray
	arr := seq.ToArray()
	if byteArr, ok := arr.(GoNativeArray); ok {
		if byteArr.Length() != 5 {
			t.Errorf("Expected length 5, got %d", byteArr.Length())
		}
		if byteArr.Select(0).(uint8) != 1 {
			t.Errorf("Expected first element 1, got %v", byteArr.Select(0))
		}
	} else {
		t.Errorf("Expected GoNativeArray, got %T", arr)
	}
}

// Test optimization detection for uint8 vs non-uint8
func TestSeqOf(t *testing.T) {
	// Test uint8 slice - should optimize
	uint8Contents := []interface{}{uint8(1), uint8(2), uint8(3)}
	seq := SeqOf(uint8Contents...)
	if !SequenceIsBackedByByteArray(seq) {
		t.Error("Expected optimization for uint8 slice")
	}

	// Verify it returns GoNativeArray
	arr := seq.ToArray()
	if _, ok := arr.(GoNativeArray); !ok {
		t.Errorf("Expected GoNativeArray, got %T", arr)
	}

	// Test non-uint8 slice - should not optimize
	intContents := []interface{}{1, 2, 3}
	seq2 := SeqOf(intContents...)
	if SequenceIsBackedByByteArray(seq2) {
		t.Error("Expected no optimization for int slice")
	}

	// Test empty slice - should not optimize
	emptyContents := []interface{}{}
	seq3 := SeqOf(emptyContents...)
	if SequenceIsBackedByByteArray(seq3) {
		t.Error("Expected no optimization for empty slice")
	}
}

func TestSeqFromArray(t *testing.T) {
	// Test uint8 slice - should not optimize
	// (in fact it should use the array without copying)
	uint8Contents := []interface{}{uint8(1), uint8(2), uint8(3)}
	seq := SeqFromArray(uint8Contents, false)
	if SequenceIsBackedByByteArray(seq) {
		t.Error("Expected no optimization for int slice")
	}

	// Mutate the array (exactly as you're not supposed to :)
	// and check the sequence changes.
	uint8Contents[1] = uint8(42)
	if seq.Select(1) != uint8(42) {
		t.Errorf("Expected element at index 1 to be 42, got %v", seq.Select(1))
	}
}

// Test refactored CompanionStruct_NativeArray_ functions
func TestNativeArrayFunctions(t *testing.T) {
	// Test Make function
	arr := Companion_NativeArray_.Make(3)
	if goArr, ok := arr.(GoNativeArray); ok {
		if goArr.Length() != 3 {
			t.Errorf("Expected length 3, got %d", goArr.Length())
		}
	} else {
		t.Errorf("Expected GoNativeArray, got %T", arr)
	}

	// Test MakeWithInit function
	initFunc := func(i uint32) interface{} { return int(i * 2) }
	arr2 := Companion_NativeArray_.MakeWithInit(3, initFunc)
	if goArr2, ok := arr2.(GoNativeArray); ok {
		if goArr2.Length() != 3 {
			t.Errorf("Expected length 3, got %d", goArr2.Length())
		}
		if goArr2.Select(1) != 2 {
			t.Errorf("Expected element at index 1 to be 2, got %v", goArr2.Select(1))
		}
	} else {
		t.Errorf("Expected GoNativeArray, got %T", arr2)
	}

	// Test Copy function with GoNativeArray
	arr3 := Companion_NativeArray_.Copy(arr2.(GoNativeArray))
	if goArr3, ok := arr3.(GoNativeArray); ok {
		if goArr3.Length() != 3 {
			t.Errorf("Expected length 3, got %d", goArr3.Length())
		}
		if goArr3.Select(1) != 2 {
			t.Errorf("Expected element at index 1 to be 2, got %v", goArr3.Select(1))
		}
	} else {
		t.Errorf("Expected GoNativeArray, got %T", arr3)
	}

	// Test Copy function with GoNativeArray
	data := []byte{10, 20, 30}
	byteSeq := SeqOfBytes(data)
	byteArr := byteSeq.ToArray()
	arr4 := Companion_NativeArray_.Copy(byteArr)
	if byteArr4, ok := arr4.(GoNativeArray); ok {
		if byteArr4.Length() != 3 {
			t.Errorf("Expected length 3, got %d", byteArr4.Length())
		}
		if byteArr4.Select(1).(uint8) != 20 {
			t.Errorf("Expected element at index 1 to be 20, got %v", byteArr4.Select(1))
		}
	} else {
		t.Errorf("Expected GoNativeArray, got %T", arr4)
	}
}

func TestArrayCopy(t *testing.T) {
	arr := NewArray(Five)
	copy := arr.arrayCopy()
	if arr.(EqualsGeneric).EqualsGeneric(copy) {
		t.Errorf("Expected array to not compare EqualsGeneric to its copy")
	}
}

func AssertImplementsSequence(s interface{}, t *testing.T) {
	_, ok := s.(Sequence)
	if !ok {
		t.Errorf("Expected %v to implement the Sequence interface", s)
	}
}

func SequenceIsBackedByByteArray(seq Sequence) bool {
	_, ok := seq.(*ArraySequence)._values.(GoNativeArray).underlying.(*arrayForByte)
	return ok
}

func TestMaximumLengthCardinality(t *testing.T) {
	size := Companion_Default___.SIZE__T__MAX()
	a := make([]byte, int(size))
	cardinality := SeqOfBytes(a).Cardinality()
	if cardinality != size {
		t.Errorf("Expected cardinality %d, got %d", size, cardinality)
	}
}

func TestCardinalityOverflow(t *testing.T) {
	size := Companion_Default___.SIZE__T__MAX() + 1
	a := make([]byte, int(size))

	defer func() {
		r := recover()
		if r == nil {
			t.Fatal("Expected Cardinality() to panic, but it didn't")
		}
		msg, ok := r.(string)
		if !ok || msg != ErrArrayLengthExceedsSizeTMax {
			t.Fatalf("Expected array length panic, got: %v", r)
		}
	}()

	SeqOfBytes(a).Cardinality()
}

func TestQuantifierNull(t *testing.T) {
	// The null of a trait is a nil interface
	isNull := func(x interface{}) bool { return x == nil }
	if !Quantifier(Iterate(SeqOf(nil)), true, isNull) {
		t.Fatal("Expected the quantifier to be true for null")
	}
}

// equalByKey is a value that hashOf cannot hash, equal to each equalByKey with
// its key, whatever the tag. Against EqualsGeneric's rule, it also equals the
// Int of its key, though that Int does not equal it.
type equalByKey struct{ key, tag int }

func (x equalByKey) EqualsGeneric(other interface{}) bool {
	if i, ok := other.(Int); ok {
		return i.Cmp(IntOf(x.key)) == 0
	}
	y, ok := other.(equalByKey)
	return ok && x.key == y.key
}

func TestHashOfAgreesWithAreEqual(t *testing.T) {
	bytes := []byte{1, 2}
	pairs := [][2]interface{}{
		{IntOfString("123456789012345678901234567890"),
			IntOfString("61728394506172839450617283945").Times(Two)},
		{RealOfString("1.5"), RealOfFrac(IntOf(6), IntOf(4))},
		{SeqOfBytes(bytes),
			Companion_Sequence_.Concatenate(SeqOf(), SeqOfBytes(bytes))},
		{TupleOf(IntOf(1), SeqOfString("x")), TupleOf(IntOf(1), SeqOf(Char('x')))},
		{SetOf(IntOf(1), IntOf(2)), SetOf(IntOf(2), IntOf(1))},
		{MultiSetOf(IntOf(1), IntOf(1), IntOf(2)),
			MultiSetOf(IntOf(2), IntOf(1), IntOf(1))},
		{MultiSetOf(IntOf(1)), MultiSetOf(IntOf(1), IntOf(2)).Update(IntOf(2), Zero)},
	}
	for _, p := range pairs {
		if !AreEqual(p[0], p[1]) {
			t.Fatalf("expected %v and %v to be equal", p[0], p[1])
		}
		h0, ok0 := hashOf(p[0])
		h1, ok1 := hashOf(p[1])
		if !ok0 || !ok1 || h0 != h1 {
			t.Errorf("expected equal hashes of %v and %v, got %x (%v) and %x (%v)",
				p[0], p[1], h0, ok0, h1, ok1)
		}
	}
	ints := []interface{}{}
	for i := 0; i <= maxHashedSize; i++ {
		ints = append(ints, IntOf(i))
	}
	nested := SeqOf(SeqOf(ints[:1]...), SeqOf(ints[1:maxHashedSize-1]...))
	// The last three have maxHashedSize + 1 elements, nested only if those of
	// its sequences count.
	for i, v := range []interface{}{SeqOf(equalByKey{1, 0}),
		TupleOf(equalByKey{1, 0}), SetOf(equalByKey{1, 0}),
		MultiSetOf(equalByKey{1, 0}), (*ArraySequence)(nil), nested,
		SetOf(ints...), MultiSetOf(ints...)} {
		if _, ok := hashOf(v); ok {
			t.Errorf("expected value %d to have no hash", i)
		}
	}
}

// padded puts distinct values before the given ones to make SetOf and
// MultiSetOf hash.
func padded(values ...interface{}) []interface{} {
	padding := []interface{}{}
	for i := 0; i <= smallCollectionSize; i++ {
		padding = append(padding, IntOf(1000+i))
	}
	return append(padding, values...)
}

// sameValue tells whether a and b are the same value: identical if Go can
// compare them, else equal and of the same type.
func sameValue(a, b interface{}) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	if reflect.TypeOf(a) != reflect.TypeOf(b) {
		return false
	}
	if reflect.TypeOf(a).Comparable() {
		return a == b
	}
	return AreEqual(a, b)
}

// sameValues tells whether a and b hold the same values in the same order (see
// sameValue).
func sameValues(a, b []interface{}) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !sameValue(a[i], b[i]) {
			return false
		}
	}
	return true
}

// referenceSetOf is SetOf without hashing.
func referenceSetOf(values ...interface{}) []interface{} {
	uniq := []interface{}{}
NEXT_INPUT:
	for _, v := range values {
		for _, u := range uniq {
			if AreEqual(u, v) {
				continue NEXT_INPUT
			}
		}
		uniq = append(uniq, v)
	}
	return uniq
}

func TestSetOfRemovesDuplicates(t *testing.T) {
	ints := []interface{}{}
	for i := 0; i < maxHashedSize; i++ {
		ints = append(ints, IntOf(i))
	}
	large := MultiSetOf(ints...)
	if _, ok := hashOf(large); !ok {
		t.Fatal("expected a multiset of maxHashedSize elements to have a hash")
	}
	// An equal multiset that, with an element of multiplicity zero, has too
	// many elements to have a hash
	larger := MultiSetOf(append(ints, IntOf(-1))...).Update(IntOf(-1), Zero)
	x := Char('x')
	inputs := [][]interface{}{
		// Values without a hash are compared with all others, as
		// AreEqual(earlier, later).
		{equalByKey{1, 0}, IntOf(1), equalByKey{2, 0}, equalByKey{1, 1},
			IntOf(3), IntOf(3), IntOf(5), equalByKey{5, 0}},
		// Values of different types can have the same hash.
		{IntOf(3), uint8(3), Char(3), CodePoint(3), IntOf(3)},
		// A map comprehension can repeat an entry.
		{NewMapBuilder().Add(Zero, x).Add(Zero, x).Add(One, x).ToMap(),
			NewMapBuilder().Add(Zero, x).Add(One, x).Add(One, x).ToMap()},
		{large, larger},
		{larger, large},
	}
	// For the inputs to test the valueIndex, padded values must build one that
	// hashes; put after a value too large to hash, they still build one, and
	// after one that cannot be hashed, they do not.
	index := newValueIndex(0)
	for _, v := range padded() {
		index.findOrAdd(v)
	}
	tooLarge := SeqOf(append(ints, IntOf(-1))...)
	if index.latest == nil || !useValueIndex(padded()) ||
		!useValueIndex(append([]interface{}{tooLarge}, padded()...)) ||
		useValueIndex(append([]interface{}{equalByKey{1, 0}}, padded()...)) {
		t.Errorf("expected a hashing valueIndex after a value with a hash " +
			"or a large one, but none after one without a hash")
	}
	for _, input := range inputs {
		values := padded(input...)
		expected, actual := referenceSetOf(values...), SetOf(values...).contents
		if !sameValues(actual, expected) {
			t.Errorf("expected %v, got %v", expected, actual)
		}
	}
}

func TestMultiSetOfCounts(t *testing.T) {
	values := []interface{}{SeqOfString("ab"), equalByKey{1, 0},
		Companion_Sequence_.Concatenate(SeqOfString("a"), SeqOfString("b")),
		equalByKey{1, 1}}
	m := MultiSetOf(padded(values...)...)
	elts := m.elts[smallCollectionSize+1:]
	if len(elts) != 2 || !sameValue(elts[0].value, values[0]) ||
		elts[0].count.Cmp(Two) != 0 ||
		!sameValue(elts[1].value, equalByKey{1, 0}) ||
		elts[1].count.Cmp(Two) != 0 {
		t.Errorf("expected ab and equalByKey{1, 0} twice each after the "+
			"padding, got %v", elts)
	}
	// A valueIndex compares the first values it holds instead of hashing them,
	// and hashes them when it holds more.
	one, two, three := IntOf(1), IntOf(2), IntOf(3)
	firsts := []interface{}{one, one, two, two, three, one, two, three}
	few := MultiSetOf(append(firsts, padded()...)...)
	for i, n := range []int{3, 3, 2} {
		e := few.elts[i]
		if !AreEqual(e.value, IntOf(i+1)) || e.count.Cmp(IntOf(n)) != 0 {
			t.Errorf("expected 1, 2 and 3 three, three and two times, got %v",
				few.elts[:3])
			break
		}
	}
	// Update compares counts by identity: unless the count it finds is the Int
	// it is given, it stores the given ab in place of the equal one.
	ab := SeqOfString("ab")
	updated := m.Update(ab, Two)
	if !sameValue(updated.elts[smallCollectionSize+1].value, ab) {
		t.Errorf("expected Update to store the given ab, got %v", updated.elts)
	}
}
