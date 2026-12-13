#![no_std]
include!(env!("VOTE_SOURCE"));
// Expose this compiler's option tags. The assertions pin the three
// representations used by the machine-level specification below.
const fn encode(x:Option<bool>)->u32 {
    (unsafe { core::mem::transmute::<Option<bool>,u8>(x) }) as u32
}
const _: () = {
    assert!(encode(None)==2);
    assert!(encode(Some(false))==0);
    assert!(encode(Some(true))==1);
};
#[no_mangle]
pub fn vote(started:bool,p:Option<bool>,q:Option<bool>,r:Option<bool>,d:Option<bool>,yes:bool)->u32 {
    let s = State {started,p,q,r,decision:d};
    let (t,plan) = record_vote(s,P,yes);
    let result = match plan { Plan::Decide(b) => b as u32, Plan::Idle => 2, _ => 3 };
    encode(t.p) | (encode(t.q)<<2) | (encode(t.r)<<4) | (encode(t.decision)<<6) | (result<<8) | ((t.started as u32)<<10)
}
