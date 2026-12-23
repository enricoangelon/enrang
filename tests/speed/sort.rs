fn sink(xs: &mut Vec<i64>, from: isize, end: isize) {
    let mut at = from;
    while at * 2 + 1 < end {
        let mut child = at * 2 + 1;
        if child + 1 < end && xs[child as usize] < xs[(child + 1) as usize] {
            child += 1;
        }
        if xs[at as usize] >= xs[child as usize] {
            return;
        }
        (xs[at as usize], xs[child as usize]) = (xs[child as usize], xs[at as usize]);
        at = child;
    }
}

fn main() {
    let start = std::time::Instant::now();
    let mut xs: Vec<i64> = Vec::new();
    let mut seed: u32 = 1;
    let mut i = 0;
    while i < 100_000 {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        xs.push(seed as i64);
        i += 1;
    }
    let n = xs.len() as isize;
    let mut i = n / 2 - 1;
    while i >= 0 {
        sink(&mut xs, i, n);
        i -= 1;
    }
    let mut end = n - 1;
    while end > 0 {
        (xs[0], xs[end as usize]) = (xs[end as usize], xs[0]);
        sink(&mut xs, 0, end);
        end -= 1;
    }
    println!("{} {} {}", xs[0], xs[50_000], xs[99_999]);
    eprintln!("{}", start.elapsed().as_nanos());
}
