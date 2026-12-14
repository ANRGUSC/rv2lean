#![no_std]
include!(env!("VOTE_SOURCE"));

#[no_mangle]
pub fn parse(tag: u8, value: u8) -> u32 {
    match decode(&[tag, value]) {
        None => 0,
        Some(Frame::Prepare) => 1,
        Some(Frame::Vote(yes)) => 2 + yes as u32,
        Some(Frame::Decision(commit)) => 4 + commit as u32,
    }
}

#[inline(always)]
fn participant(ready: bool, willing: bool, decision: Option<bool>, tag: u8, value: u8) -> u32 {
    let state = State {
        started: ready,
        decision,
        ..State::fresh()
    };
    let (next, action) = on_frame(P, willing, state, COORDINATOR, &[tag, value]);
    let plan = match action {
        Plan::Idle => 0,
        Plan::Vote(b) => 2 + b as u32,
        Plan::Report(b) => 4 + b as u32,
        _ => 7,
    };
    let d = next.decision.map(u8::from).unwrap_or(2u8) as u32;
    (next.started as u32) | (d << 1) | (plan << 3)
}

#[no_mangle]
pub fn timer(started: bool, token: u8) -> u32 {
    let (next, plan) = on_timer(
        COORDINATOR,
        State {
            started,
            ..State::fresh()
        },
        token,
    );
    next.started as u32 + 2 * matches!(plan, Plan::Prepare) as u32
}

#[no_mangle]
pub fn encode_wire(kind: u32, value: bool) -> u32 {
    let bytes = match kind {
        1 => prepare_frame(),
        2 => vote_frame(value),
        3 => decision_frame(value),
        _ => [0, 0],
    };
    u16::from_le_bytes(bytes) as u32
}

#[no_mangle]
pub fn prepare(ready: bool, willing: bool, decision: Option<bool>) -> u32 {
    participant(ready, willing, decision, 1, 0)
}

#[no_mangle]
pub fn accept_decision(ready: bool, willing: bool, decision: Option<bool>, value: bool) -> u32 {
    participant(ready, willing, decision, 3, value as u8)
}
