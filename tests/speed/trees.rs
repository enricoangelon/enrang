struct Tree {
    left: Option<Box<Tree>>,
    right: Option<Box<Tree>>,
}

fn grown(depth: i32) -> Tree {
    let mut tree = Tree { left: None, right: None };
    if depth > 0 {
        tree.left = Some(Box::new(grown(depth - 1)));
        tree.right = Some(Box::new(grown(depth - 1)));
    }
    tree
}

fn nodes(tree: &Tree) -> i32 {
    let mut n = 1;
    if let Some(left) = &tree.left {
        n += nodes(left);
    }
    if let Some(right) = &tree.right {
        n += nodes(right);
    }
    n
}

fn main() {
    let start = std::time::Instant::now();
    let mut total = 0;
    let mut i = 0;
    while i < 20 {
        total += nodes(&grown(11));
        i += 1;
    }
    println!("{total}");
    eprintln!("{}", start.elapsed().as_nanos());
}
