#![no_std]

//@ rv2lean bigger: result == max(a0, a1)
#[no_mangle]
pub extern "C" fn bigger(x: u32, y: u32) -> u32 {
    if y > x { y } else { x }
}
