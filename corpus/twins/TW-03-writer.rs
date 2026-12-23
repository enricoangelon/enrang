// TW-03-writer: a number read through a writing reference into the list it is pushed to.
// rustc reserves the receiver before the argument; Enrang borrows it after.
fn main() {
    let mut xs = vec![1, 2];
    let r = &mut xs[0];
    *r = 5;
    xs.push(*r);
    println!("{xs:?}");
}
