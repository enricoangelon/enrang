// TW-04-replaced: a borrowing value replaced by one made of what its own method returned.
struct Pen<'a> {
    to: &'a mut Vec<i64>,
}

impl<'a> Pen<'a> {
    fn new(to: &'a mut Vec<i64>) -> Pen<'a> {
        Pen { to }
    }
    fn add(&mut self, n: i64) {
        self.to.push(n);
    }
    fn list(&mut self) -> &mut Vec<i64> {
        self.to
    }
}

fn main() {
    let mut xs = vec![1];
    let mut p = Pen::new(&mut xs);
    p.add(2);
    p = Pen::new(p.list());
    println!("{xs:?}");
}
