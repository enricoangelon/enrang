fn fib(n: i32) -> i32 {
    if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}

fn main() {
    let start = std::time::Instant::now();
    println!("{}", fib(30));
    eprintln!("{}", start.elapsed().as_nanos());
}
