// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

package dafny;

import java.util.List;

/**
 * A wrapper for an array that may be of primitive type.  Essentially acts as
 * one "big box" for many primitives, as an alternative to putting each in their
 * own box.  Much faster than using {@link java.lang.reflect.Array} operations
 * to operate on possibly-primitive arrays.
 *
 * This isn't used by generated Dafny code, which directly uses values of type
 * Object when the element type isn't known, relying on a {@link TypeDescriptor} passed
 * in.  It's much more pleasant to use, and more type-safe, than the bare
 * {@link TypeDescriptor} operations, however, so extern implementors may be interested.
 * It is also used to implement {@link DafnySequence}.
 *
 * @param <T> The type of the elements in the array, or if that type is
 *            primitive, the boxed version of that type (e.g., {@link Integer}
 *            for int).
 */
public final class Array<T> implements Cloneable {
    private final TypeDescriptor<T> eltType;
    private final Object array;

    private Array(TypeDescriptor<T> eltType, Object array) {
        this.eltType = eltType;
        this.array = array;
    }

    public static <T> Array<T> newArray(TypeDescriptor<T> eltType, int length) {
        return new Array<T>(eltType, eltType.newArray(length));
    }

    public static <T> Array<T> fromList(TypeDescriptor<T> eltType, List<T> elements) {
        return new Array<T>(eltType, eltType.toArray(elements));
    }

    public TypeDescriptor<T> elementType() {
        return eltType;
    }

    public Object unwrap() {
        return array;
    }

    public T get(int index) {
        return eltType.getArrayElement(array, index);
    }

    public void set(int index, T value) {
        eltType.setArrayElement(array, index, value);
    }

    public int length() {
        return eltType.getArrayLength(array);
    }

    public void fill(T value) {
        eltType.fillArray(array, value);
    }

    public Array<T> copy() {
        return new Array<T>(eltType, eltType.cloneArray(array));
    }

    @SuppressWarnings("SuspiciousSystemArraycopy")
    public void copy(int offset, Array<T> to, int toOffset, int length) {
        System.arraycopy(this.array, offset, to.array, toOffset, length);
    }

    public Array<T> copyOfRange(int lo, int hi) {
        Array<T> newArray = newArray(eltType, hi - lo);
        copy(lo, newArray, 0, hi - lo);
        return newArray;
    }

    // When a "seq<A>" is converted to a "seq<P>", for a class A that extends the trait P, its elements stay in an A[] with
    // a type descriptor for A, which cannot store any other P. Unlike set() and copy(), the next two methods then move the
    // elements to an Object[].

    /**
     * Returns a copy with "value" at "index". The value need not be an instance of the element type of this array.
     */
    Array<T> copyAndSet(int index, T value) {
        boolean fits = eltType.isPrimitive() || value == null || eltType.boxedClass.isInstance(value);
        Array<T> result = fits ? copy() : widen(length());
        result.set(index, value);
        return result;
    }

    /**
     * Copies "source" to position "offset" of this array and returns this array. If the elements do not fit, returns
     * instead an array that has the first "offset" elements of this array and those of "source".
     */
    Array<T> append(int offset, Array<T> source) {
        Array<T> result = this;
        try {
            source.copy(0, result, offset, source.length());
        } catch (ArrayStoreException e) {
            result = widen(offset);
            source.copy(0, result, offset, source.length());
        }
        return result;
    }

    // Returns an Object[] of the length of this array, with the first "count" elements of this array
    @SuppressWarnings("unchecked")
    private Array<T> widen(int count) {
        Array<T> result = newArray((TypeDescriptor<T>) TypeDescriptor.OBJECT, length());
        copy(0, result, 0, count);
        return result;
    }

    public boolean shallowEquals(Array<T> other) {
        return eltType.arrayShallowEquals(this.array, other.array);
    }

    public static <T> Array<T> wrap(TypeDescriptor<T> eltType, Object array) {
        return new Array<T>(eltType, array);
    }

    // Note: We need the element type passed in here because otherwise the
    // actual type of the array might not be T[] but S[] where S is a subclass
    // of T.
    public static <T> Array<T> wrap(TypeDescriptor<T> eltType, T[] array) {
        return new Array<T>(eltType, array);
    }

    public static Array<Byte> wrap(byte[] array) {
        return new Array<Byte>(TypeDescriptor.BYTE, array);
    }

    public static Array<Short> wrap(short[] array) {
        return new Array<Short>(TypeDescriptor.SHORT, array);
    }

    public static Array<Integer> wrap(int[] array) {
        return new Array<Integer>(TypeDescriptor.INT, array);
    }

    public static Array<Long> wrap(long[] array) {
        return new Array<Long>(TypeDescriptor.LONG, array);
    }

    public static Array<Boolean> wrap(boolean[] array) {
        return new Array<Boolean>(TypeDescriptor.BOOLEAN, array);
    }

    public static Array<Character> wrap(char[] array) {
        return new Array<Character>(TypeDescriptor.CHAR, array);
    }

    public static Object unwrap(Array<?> array) {
        return array.unwrap();
    }

    @SuppressWarnings("unchecked")
    public static <T> T[] unwrapObjects(Array<T> array) {
        return (T[]) array.array;
    }

    public static byte[] unwrapBytes(Array<Byte> array) {
        return (byte[]) array.array;
    }

    public static short[] unwrapShorts(Array<Short> array) {
        return (short[]) array.array;
    }

    public static int[] unwrapInts(Array<Integer> array) {
        return (int[]) array.array;
    }

    public static long[] unwrapLongs(Array<Long> array) {
        return (long[]) array.array;
    }

    public static boolean[] unwrapBooleans(Array<Boolean> array) {
        return (boolean[]) array.array;
    }

    public static char[] unwrapChars(Array<Character> array) {
        return (char[]) array.array;
    }
}
