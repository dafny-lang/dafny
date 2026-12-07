#![allow(non_snake_case)]

pub mod host_math {
    pub fn increment(
        value: &::dafny_runtime::DafnyInt,
    ) -> ::dafny_runtime::DafnyInt {
        value.clone() + ::dafny_runtime::int!(1)
    }
}
