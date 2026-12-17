//! Two-pass bitmask cursor matcher for finite-lookahead EBNF alternatives.

/// Assigns each element of `children` to its matched EBNF leaf index using a
/// two-pass forward/backward bitmask automaton (at most 64 leaves).
#[must_use]
pub fn bind_u64<T, F>(
    children: &[T],
    classify: F,
    first_mask: u64,
    last_mask: u64,
    follow_masks: &[u64],
    pred_masks: &[u64],
    sym_masks: &[u64],
) -> Vec<usize>
where
    F: Fn(&T) -> usize,
{
    let n = children.len();
    if n == 0 {
        return Vec::new();
    }
    let mut active: Vec<u64> = Vec::with_capacity(n);
    let mut cur = first_mask & sym_masks[classify(&children[0])];
    debug_assert!(cur != 0, "u64 lookahead rejected child 0");
    active.push(cur);
    for ch in &children[1..] {
        let sym = classify(ch);
        let mut next = 0u64;
        let mut m = cur;
        while m != 0 {
            let u = m.trailing_zeros() as usize;
            next |= follow_masks[u];
            m &= m - 1;
        }
        cur = next & sym_masks[sym];
        debug_assert!(cur != 0, "u64 lookahead rejected child");
        active.push(cur);
    }
    let mut assigned = vec![0usize; n];
    let mut pos = (active[n - 1] & last_mask).trailing_zeros() as usize;
    assigned[n - 1] = pos;
    for i in (1..n).rev() {
        pos = (active[i - 1] & pred_masks[pos]).trailing_zeros() as usize;
        assigned[i - 1] = pos;
    }
    assigned
}
