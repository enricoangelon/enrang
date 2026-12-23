fn main() {
    let start = std::time::Instant::now();
    let mut lines: Vec<String> = Vec::new();
    let mut total: isize = 0;
    let mut i = 0;
    while i < 20_000 {
        let mut line = String::new();
        let mut j = 0;
        while j < 8 {
            line += "ab";
            j += 1;
        }
        line += &format!("{i}");
        total += line.len() as isize;
        if i % 100 == 0 {
            lines.push(line);
        }
        i += 1;
    }
    let mut found = 0;
    for line in &lines {
        if line.contains("b19") {
            found += 1;
        }
    }
    println!("{total} {found}");
    eprintln!("{}", start.elapsed().as_nanos());
}
