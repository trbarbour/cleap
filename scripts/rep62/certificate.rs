// Step REP62: find a certificate for the search in Cleap/Bridge/REP62Search.lean. Nothing relies on this program: a wrong
// certificate makes the search in Lean fail, or gives all tables all the same.
//
//     rustc -O -o /tmp/certificate scripts/rep62/certificate.rs && /tmp/certificate 6
//
// It prints the lines of the certificate for so many letters (3 to 6), as they are in the test modules. Six takes 5 s.
//
// The search looks for a word for each demand (a letter `m`, a word without it). It takes a demand with one possible word
// at once. Otherwise it tries every open demand and keeps the one after whose words the most is settled. When a branch
// fails, only the words that the failure needs stay in the certificate, found backwards from the demand without a word.

use std::collections::HashMap;

type Word = Vec<u8>;

struct Problem {
    words: Vec<Word>,
    demands: Vec<Word>,        // the letter, then the word without it
    serves: Vec<Vec<usize>>,   // for each demand the words that serve it
    demands_of: Vec<Vec<usize>>, // for each word the demands that it serves
}

fn problem(letters: u8) -> Problem {
    let mut words: Vec<Word> = vec![vec![]];
    let mut next = 0;
    while next < words.len() {
        for c in 0..letters {
            if !words[next].contains(&c) {
                let mut longer = words[next].clone();
                longer.push(c);
                words.push(longer);
            }
        }
        next += 1;
    }
    let index: HashMap<Word, usize> = words.iter().cloned().enumerate().map(|(i, w)| (w, i)).collect();
    let (mut demands, mut serves) = (vec![], vec![]);
    let mut demands_of = vec![vec![]; words.len()];
    for m in 0..letters {
        for u in words.iter().filter(|u| !u.contains(&m)) {
            let mut row = vec![index[u]];
            for i in 0..=u.len() {
                let mut w = u.clone();
                w.insert(i, m);
                row.push(index[&w]);
            }
            for &w in &row {
                demands_of[w].push(serves.len());
            }
            serves.push(row);
            let mut demand = vec![m];
            demand.extend(u);
            demands.push(demand);
        }
    }
    Problem { words, demands, serves, demands_of }
}

#[derive(Clone, Copy, PartialEq)]
enum Status {
    Open,
    In,
    Out,
}

#[derive(Clone)]
struct State {
    status: Vec<Status>,
    options: Vec<usize>,         // open words for each demand
    server: Vec<Option<usize>>,  // the word that serves a demand
    time: Vec<usize>,            // when a word was taken; 0 for the pairs at the start
    trail: Vec<(Option<usize>, usize)>, // the demand (none for a choice) and its word
    now: usize,
}

enum Tree {
    Table,
    Demand(usize, Vec<Tree>), // a child for each word that shares no demand with those that are there
}

impl Problem {
    /// Take a word. Returns a demand that is left without a word, if there is one.
    fn take(&self, s: &mut State, queue: &mut Vec<usize>, via: Option<usize>, w: usize) -> Option<usize> {
        s.now += 1;
        s.status[w] = Status::In;
        s.time[w] = s.now;
        s.trail.push((via, w));
        for &d in &self.demands_of[w] {
            assert!(s.server[d].is_none());
            s.server[d] = Some(w);
        }
        let mut failed = None;
        for &d in &self.demands_of[w] {
            for &v in &self.serves[d] {
                if s.status[v] == Status::Open {
                    s.status[v] = Status::Out;
                    for &e in &self.demands_of[v] {
                        s.options[e] -= 1;
                        if s.server[e].is_none() {
                            match s.options[e] {
                                0 => failed = Some(e),
                                1 => queue.push(e),
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
        failed
    }

    /// Take the words that are the only ones left for a demand.
    fn settle(&self, s: &mut State, mut queue: Vec<usize>) -> Option<usize> {
        let mut i = 0;
        while i < queue.len() {
            let d = queue[i];
            i += 1;
            if s.server[d].is_some() {
                continue;
            }
            match self.serves[d].iter().copied().find(|&v| s.status[v] == Status::Open) {
                None => return Some(d),
                Some(w) => {
                    let failed = self.take(s, &mut queue, Some(d), w);
                    if failed.is_some() {
                        return failed;
                    }
                }
            }
        }
        None
    }

    /// Mark words taken before `time` that exclude the words for `d`, except those in `kept`.
    fn blame(&self, s: &State, d: usize, time: usize, kept: &[usize], needed: &mut [bool]) {
        for v in self.serves[d].iter().filter(|v| !kept.contains(v)) {
            let by: Vec<usize> =
                self.demands_of[*v].iter().filter_map(|&e| s.server[e]).filter(|&w| s.time[w] < time).collect();
            if !by.iter().any(|&w| needed[w] || s.time[w] == 0) {
                needed[*by.iter().min_by_key(|&&w| s.time[w]).expect("excluded by some word")] = true;
            }
        }
    }

    /// Put the forced words since `from` in front of the tree, as far as they are needed.
    fn wrap(&self, s: &State, from: usize, mut tree: Tree, mut needed: Vec<bool>) -> (Tree, Vec<bool>) {
        for &(via, w) in s.trail[from..].iter().rev() {
            if needed[w] {
                needed[w] = false;
                let d = via.expect("a forced word");
                self.blame(s, d, s.time[w], &[w], &mut needed);
                tree = Tree::Demand(d, vec![tree]);
            }
        }
        (tree, needed)
    }

    fn solve(&self, s: &State, from: usize) -> (Tree, Vec<bool>) {
        let mut open: Vec<usize> = (0..self.demands.len()).filter(|&d| s.server[d].is_none()).collect();
        if open.is_empty() {
            let needed = (0..self.words.len()).map(|w| s.status[w] == Status::In && s.time[w] > 0).collect();
            return self.wrap(s, from, Tree::Table, needed);
        }
        open.sort_by_key(|&d| s.options[d]);
        let mut best = f64::MAX;
        let mut chosen = open[0];
        let mut branches: Vec<(usize, State, Option<usize>)> = vec![];
        for &d in open.iter().take(1000) {
            let mut row = vec![];
            let mut score = 0.0;
            for &w in self.serves[d].iter().filter(|&&w| s.status[w] == Status::Open) {
                let (mut t, mut queue) = (s.clone(), vec![]);
                let failed = self.take(&mut t, &mut queue, None, w).or_else(|| self.settle(&mut t, queue));
                let size = (t.trail.len() - s.trail.len()) as f64;
                score += if failed.is_none() { (-size / 14.0).exp2() * 1000.0 } else { size * 0.001 };
                row.push((w, t, failed));
            }
            if score < best {
                (best, chosen, branches) = (score, d, row);
            }
        }
        let here = s.trail.len();
        let mut needed = vec![false; self.words.len()];
        let (mut kept, mut children) = (vec![], vec![]);
        for (w, t, failed) in &branches {
            let (tree, mut more) = match failed {
                Some(d) => {
                    let mut more = vec![false; self.words.len()];
                    self.blame(t, *d, usize::MAX, &[], &mut more);
                    self.wrap(t, here + 1, Tree::Demand(*d, vec![]), more)
                }
                None => self.solve(t, here + 1),
            };
            if !more[*w] {
                return self.wrap(s, from, tree, more); // the choice doesn't matter
            }
            more[*w] = false;
            needed.iter_mut().zip(more).for_each(|(n, m)| *n |= m);
            kept.push(*w);
            children.push(tree);
        }
        self.blame(s, chosen, usize::MAX, &kept, &mut needed);
        self.wrap(s, from, Tree::Demand(chosen, children), needed)
    }
}

/// The place of a word in alphabetic order.
fn rank(w: &[u8], letters: usize) -> usize {
    let mut sizes = vec![1];
    for k in 1..letters {
        sizes.push(1 + k * sizes[k - 1]);
    }
    let before = |i: usize| w[..i].iter().filter(|&&y| y < w[i]).count();
    (0..w.len()).map(|i| 1 + (w[i] as usize - before(i)) * sizes[letters - 1 - i]).sum()
}

fn numbers(p: &Problem, letters: usize, tree: &Tree, out: &mut Vec<usize>) {
    match tree {
        Tree::Table => out.push(0),
        Tree::Demand(d, children) => {
            out.push(rank(&p.demands[*d], letters));
            children.iter().for_each(|t| numbers(p, letters, t, out));
        }
    }
}

fn main() {
    let letters: u8 = std::env::args().nth(1).and_then(|a| a.parse().ok()).expect("the number of letters");
    assert!((3..=6).contains(&letters));
    let p = problem(letters);
    let mut s = State {
        status: vec![Status::Open; p.words.len()],
        options: p.serves.iter().map(Vec::len).collect(),
        server: vec![None; p.demands.len()],
        time: vec![0; p.words.len()],
        trail: vec![],
        now: 0,
    };
    let mut queue = vec![];
    for (i, w) in p.words.iter().enumerate() {
        if w.len() == 2 && w[0] < w[1] {
            assert!(p.take(&mut s, &mut queue, None, i).is_none());
            s.time[i] = 0;
        }
    }
    s.trail.clear();
    assert!(p.settle(&mut s, queue).is_none());
    let (tree, _) = p.solve(&s, 0);
    let mut out = vec![];
    numbers(&p, letters as usize, &tree, &mut out);
    eprintln!("{} numbers, {} tables", out.len(), out.iter().filter(|&&n| n == 0).count());
    let lines: Vec<String> = out
        .chunks(36)
        .map(|row| format!("  0x1{}", row.iter().map(|n| format!("{n:03x}")).collect::<String>()))
        .collect();
    println!("{}", lines.join(",\n"));
}
