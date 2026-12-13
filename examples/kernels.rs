#![no_std]

#[no_mangle]
pub extern "C" fn mix(x: u32, y: u32, z: u32) -> u32 {
    z.wrapping_add(y.wrapping_mul(x))
}

#[no_mangle]
pub extern "C" fn bigger(x: u32, y: u32) -> u32 {
    if y > x { y } else { x }
}

#[no_mangle]
pub extern "C" fn square_n(mut x: u32, mut n: u32) -> u32 {
    while n > 0 {
        x = x.wrapping_mul(x);
        n -= 1;
    }
    x
}
