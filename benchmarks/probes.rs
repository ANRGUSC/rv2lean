#[no_mangle]
pub extern "C" fn constant(x:u32)->u32 { x ^ 0x1badb002 }
#[no_mangle]
pub extern "C" fn eight(a:u32,b:u32,c:u32,d:u32,e:u32,f:u32,g:u32,h:u32)->u32 {
    (a+b) ^ (c+d) ^ (e+f) ^ (g+h)
}
#[no_mangle]
pub extern "C" fn divide(x:i32,y:i32)->i32 { if y==0 {-1} else {x.wrapping_div(y)} }
#[no_mangle]
pub extern "C" fn remainder(x:i32,y:i32)->i32 { if y==0 {x} else {x.wrapping_rem(y)} }
#[no_mangle]
pub extern "C" fn high(x:i32,y:i32)->i32 { ((x as i64 * y as i64)>>32) as i32 }
#[no_mangle]
pub unsafe extern "C" fn read_word(p:*const u32)->u32 { *p.add(1)+3 }
#[no_mangle]
pub unsafe extern "C" fn read_pair(p:*const u8)->u32 { *p as u32 + *p.add(1) as u32 }
#[no_mangle]
pub unsafe extern "C" fn sum_bytes(p:*const u8,n:usize)->u32 {
    let mut s=0;
    for i in 0..n {s += *p.add(i) as u32}
    s
}
#[no_mangle]
pub extern "C" fn recurrence(mut x:u32,mut n:u32,z:u32)->u32 {
    while n>0 { x=x*x+z; n-=1; }
    x
}
#[no_mangle]
#[inline(never)]
pub extern "C" fn affine(x:u32)->u32 { (x*3)^7 }
#[no_mangle]
pub extern "C" fn compose(x:u32)->u32 { affine(x)+5 }
#[no_mangle]
pub extern "C" fn indirect(x:u32,f:extern "C" fn(u32)->u32)->u32 { f(x) }
#[no_mangle]
#[inline(never)]
pub extern "C" fn square(x:u32)->u32 { x*x }
#[no_mangle]
pub extern "C" fn caller(x:u32)->u32 { square(x)+1 }
#[no_mangle]
pub unsafe extern "C" fn bump(p:*mut u8,n:usize)->u32 {
    let mut sum=0;
    for i in 0..n { let v=(*p.add(i)).wrapping_add(1); *p.add(i)=v; sum+=v as u32; }
    sum
}
#[no_mangle]
pub extern "C" fn nested(mut x:u32,mut n:u32,m:u32)->u32 {
    while n!=0 {for j in 0..m {x=x*x+j;} x^=n; n-=1}
    x
}
