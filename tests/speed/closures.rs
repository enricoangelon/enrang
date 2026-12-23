fn main() {
    let start = std::time::Instant::now();
    let mut xs: Vec<i64> = Vec::new();
    let mut i = 0;
    while i < 10_000 {
        xs.push(i);
        i += 1;
    }
    let mut sum: i64 = 0;
    let mut turn: i64 = 0;
    while turn < 20 {
        let some: Vec<i64> = xs.iter().map(|x| *x * turn + 1).collect();
        let some: Vec<i64> = some.iter().filter(|x| **x % 3 == 0).copied().collect();
        sum += some.iter().fold(0, |a, x| a + *x);
        turn += 1;
    }
    println!("{sum}");
    eprintln!("{}", start.elapsed().as_nanos());
}
