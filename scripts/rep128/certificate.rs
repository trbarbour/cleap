//! Certificates for the search that leaves the absent list open (step REP128, Cleap/Bridge/REP128Open.lean).
//!
//! Nothing trusts this program: the kernel checks what it writes. It reads the lists that are possible, all of one length,
//! and refutes all others of this length, one of each list and its mirror image. It writes Lean text:
//!
//!     rustc -O -o /tmp/certificate128 scripts/rep128/certificate.rs
//!     /tmp/certificate128 PART CHUNK < possible.txt > out.txt
//!
//! `PART` is the greatest number of steps of a known set, and `CHUNK` the number of steps of one theorem.

use std::collections::{HashMap, HashSet};
use std::io::Read;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

type Word = Vec<u8>;

/// A set of lists of the length in question, by their places.
#[derive(Clone, Copy, PartialEq)]
struct Set([u64; 12]);

impl Set {
    const EMPTY: Set = Set([0; 12]);
    fn zip(self, other: Set, f: impl Fn(u64, u64) -> u64) -> Set {
        let mut r = self;
        r.0.iter_mut().zip(other.0).for_each(|(a, b)| *a = f(*a, b));
        r
    }
    fn and(self, other: Set) -> Set {
        self.zip(other, |a, b| a & b)
    }
    fn or(self, other: Set) -> Set {
        self.zip(other, |a, b| a | b)
    }
    fn minus(self, other: Set) -> Set {
        self.zip(other, |a, b| a & !b)
    }
    fn none(self) -> bool {
        self == Set::EMPTY
    }
    fn len(self) -> u32 {
        self.0.iter().map(|x| x.count_ones()).sum()
    }
    fn has(self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 == 1
    }
    fn add(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }
}

/// The words and demands have the same numbers: the demand of `m` and `u` is the word `m :: u`.
struct Problem {
    words: Vec<Word>,
    /// The words that serve a demand, in the order of the Lean program.
    row: Vec<Vec<usize>>,
    /// The demands of a word.
    asks: Vec<Vec<usize>>,
    /// The absent lists that serve a demand, and those that are a word.
    set: Vec<Set>,
    own: Vec<Set>,
    /// The state with the words that each table has.
    root: State,
}

#[derive(Clone)]
struct State {
    /// The lists that are left.
    open: Set,
    /// For each word that isn't known the lists that it leaves.
    leaves: Vec<Set>,
    known: Vec<bool>,
    /// How many known words serve a demand.
    served: Vec<u8>,
}

/// The kinds of a step, with their demand. The numbers are those of the Lean program.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Branch = 0,
    Narrow = 1,
    Twice = 2,
}

#[derive(Clone)]
enum Tree {
    /// No list is left.
    End,
    /// The state with this number in the list of the parts.
    Part(usize),
    /// For a branch, one tree for each word that leaves a list; otherwise one tree.
    Step(Kind, usize, Vec<Tree>),
}

fn words() -> Vec<Word> {
    fn grow(w: &mut Word, out: &mut Vec<Word>) {
        out.push(w.clone());
        for x in 0..6 {
            if !w.contains(&x) {
                w.push(x);
                grow(w, out);
                w.pop();
            }
        }
    }
    let mut out = vec![];
    grow(&mut vec![], &mut out);
    out
}

fn mirror(w: &[u8]) -> Word {
    w.iter().rev().map(|x| 5 - x).collect()
}

impl Problem {
    fn new(possible: &HashSet<Word>) -> (Problem, Vec<usize>, Vec<usize>) {
        let words = words();
        let len = possible.iter().next().expect("a possible list").len();
        let index: HashMap<Word, usize> = words.iter().cloned().zip(0..).collect();
        let lists: Vec<usize> = (0..words.len()).filter(|&i| words[i].len() == len).collect();
        let mut own = vec![Set::EMPTY; words.len()];
        lists.iter().enumerate().for_each(|(k, &i)| own[i].add(k));
        let mut row = vec![vec![]; words.len()];
        let mut asks = vec![vec![]; words.len()];
        let mut set = vec![Set::EMPTY; words.len()];
        for d in 1..words.len() {
            let (m, u) = (words[d][0], &words[d][1..]);
            row[d].push(index[u]);
            row[d].extend((0..=u.len()).map(|i| index[&[&u[..i], &[m], &u[i..]].concat()]));
            for &w in &row[d] {
                asks[w].push(d);
                set[d] = set[d].or(own[w]);
            }
        }
        // Of a list and its mirror image the first is refuted.
        let refute = |w: &Word| !possible.contains(w) && !possible.contains(&mirror(w)) && *w <= mirror(w);
        let open: Vec<usize> = lists.into_iter().filter(|&i| refute(&words[i])).collect();
        let all = open.iter().fold(Set::EMPTY, |s, &i| s.or(own[i]));
        let root = State {
            open: all,
            leaves: own.iter().map(|&o| all.minus(o)).collect(),
            known: vec![false; words.len()],
            served: vec![0; words.len()],
        };
        let mut sure: Vec<Word> = vec![vec![]];
        for a in 0..6 {
            for b in a + 1..6 {
                sure.push(vec![a, b]);
                sure.extend((b + 1..6).map(|c| vec![c, b, a]));
            }
        }
        let sure: Vec<usize> = sure.iter().map(|w| index[w]).collect();
        let mut p = Problem { words, row, asks, set, own, root };
        p.root = p.start(&sure);
        (p, sure, open)
    }

    /// The root with some more words.
    fn start(&self, words: &[usize]) -> State {
        let mut s = self.root.clone();
        words.iter().for_each(|&w| self.add(&mut s, w));
        s
    }

    fn add(&self, s: &mut State, w: usize) {
        s.open = s.open.and(s.leaves[w]);
        s.known[w] = true;
        for &d in &self.asks[w] {
            s.served[d] += 1;
            if s.served[d] == 1 {
                for &v in &self.row[d] {
                    s.leaves[v] = s.leaves[v].and(self.set[d]);
                }
            }
        }
    }

    /// The words that can serve a demand, if some list is left with them.
    fn live(&self, s: &State, d: usize) -> Vec<usize> {
        let ok = |&w: &usize| !s.known[w] && !s.open.and(s.leaves[w]).none();
        self.row[d].iter().copied().filter(ok).collect()
    }

    /// The lists that are left after a step that isn't a branch.
    fn narrow(&self, s: &State, kind: Kind, d: usize) -> Set {
        let mut one = Set::EMPTY;
        let mut two = Set::EMPTY;
        for &w in &self.row[d] {
            let leaves = if s.known[w] { s.open } else { s.open.and(s.leaves[w]) };
            two = two.or(leaves.and(one));
            one = one.or(leaves);
        }
        match kind {
            Kind::Twice => s.open.minus(self.set[d]).or(two.and(self.set[d])),
            _ => one,
        }
    }

    fn kinds(s: &State, d: usize) -> Option<Kind> {
        match s.served[d] {
            0 => Some(Kind::Narrow),
            1 => Some(Kind::Twice),
            _ => None,
        }
    }

    /// All that follows without a choice: the steps, and whether no list is left.
    fn follow(&self, s: &mut State) -> (Vec<(Kind, usize)>, bool) {
        let mut steps = vec![];
        loop {
            let mut gains: Vec<(Kind, usize, Set)> = vec![];
            let mut all = Set::EMPTY;
            for d in 1..self.row.len() {
                if let Some(kind) = Problem::kinds(s, d) {
                    let gone = s.open.minus(self.narrow(s, kind, d));
                    if !gone.none() {
                        all = all.or(gone);
                        gains.push((kind, d, gone));
                    }
                }
            }
            let mut rest = all;
            while !rest.none() {
                let &(kind, d, gone) = gains.iter().max_by_key(|g| g.2.and(rest).len()).unwrap();
                s.open = self.narrow(s, kind, d);
                rest = rest.minus(gone);
                steps.push((kind, d));
            }
            if s.open.none() {
                return (steps, true);
            }
            let mut found = false;
            for d in 1..self.row.len() {
                if s.served[d] == 0 {
                    let live = self.live(s, d);
                    if live.len() < 2 {
                        steps.push((Kind::Branch, d));
                        found = true;
                        match live.first() {
                            Some(&w) => self.add(s, w),
                            None => s.open = Set::EMPTY,
                        }
                        if s.open.none() {
                            return (steps, true);
                        }
                    }
                }
            }
            if !found {
                return (steps, false);
            }
        }
    }

    fn unserved(s: &State) -> f64 {
        s.served[1..].iter().filter(|&&n| n == 0).count() as f64
    }

    /// The demand with the least estimate of the work after it, and for each of its words what follows.
    fn choose(&self, s: &State, look: usize) -> (usize, Vec<(State, Vec<(Kind, usize)>, bool)>) {
        let mut ds: Vec<(usize, usize)> =
            (1..self.row.len()).filter(|&d| s.served[d] == 0).map(|d| (self.live(s, d).len(), d)).collect();
        ds.sort();
        let (here, lists) = (Problem::unserved(s), f64::from(s.open.len()).log2());
        let mut best: Option<(f64, usize, Vec<_>)> = None;
        for &(_, d) in ds.iter().take(look) {
            let (mut cost, mut next) = (0.0, vec![]);
            for w in self.live(s, d) {
                let mut t = s.clone();
                self.add(&mut t, w);
                let (steps, done) = self.follow(&mut t);
                cost += if done {
                    0.02
                } else {
                    let fewer = lists - f64::from(t.open.len()).log2();
                    (-(here - Problem::unserved(&t)) / 100.0 - fewer / 3.0).exp2()
                };
                next.push((t, steps, done));
                if best.as_ref().is_some_and(|b| cost >= b.0) {
                    break;
                }
            }
            if best.as_ref().is_none_or(|b| cost < b.0) {
                best = Some((cost, d, next));
            }
        }
        let (_, d, next) = best.expect("a demand without a word");
        (d, next)
    }

    fn wrap(steps: Vec<(Kind, usize)>, tree: Tree) -> Tree {
        steps.into_iter().rev().fold(tree, |t, (kind, d)| Tree::Step(kind, d, vec![t]))
    }

    fn search(&self, s: &State) -> Tree {
        let (d, next) = self.choose(s, 30);
        let trees = next.into_iter().map(|(t, steps, done)| {
            Problem::wrap(steps, if done { Tree::End } else { self.search(&t) })
        });
        Tree::Step(Kind::Branch, d, trees.collect())
    }

    /// The states after a step. That without a list is left out.
    fn step(&self, s: &State, kind: Kind, d: usize) -> Vec<State> {
        let mut out = vec![];
        if kind == Kind::Branch {
            for w in self.live(s, d) {
                out.push(s.clone());
                self.add(out.last_mut().unwrap(), w);
            }
        } else {
            let open = self.narrow(s, kind, d);
            if !open.none() {
                out.push(State { open, ..s.clone() });
            }
        }
        out
    }

    /// Whether the tree refutes the state.
    fn check(&self, s: &State, tree: &Tree) -> bool {
        match tree {
            _ if s.open.none() => true,
            Tree::End | Tree::Part(_) => false,
            Tree::Step(kind, d, trees) => {
                if *kind != Kind::Twice && s.served[*d] > 0 {
                    return false;
                }
                let next = self.step(s, *kind, *d);
                next.is_empty() || next.len() == trees.len() && next.iter().zip(trees).all(|(s, t)| self.check(s, t))
            }
        }
    }

    /// The tree without the steps that it doesn't need. Steps with one tree are left out if what follows is enough.
    fn trim(&self, s: &State, tree: Tree) -> Tree {
        if s.open.none() {
            return Tree::End;
        }
        let Tree::Step(kind, d, mut trees) = tree else { return tree };
        if trees.len() == 1 && self.check(s, &trees[0]) {
            return self.trim(s, trees.pop().unwrap());
        }
        let next = self.step(s, kind, d);
        let trees: Vec<Tree> = next.iter().zip(trees).map(|(s, t)| self.trim(s, t)).collect();
        if trees.len() == 1 && self.check(s, &trees[0]) {
            return trees.into_iter().next().unwrap();
        }
        Tree::Step(kind, d, trees)
    }

    /// The whole search, with several threads for the states after the first choices.
    fn solve(&self) -> Tree {
        let mut top: Vec<(Option<(usize, Vec<Vec<(Kind, usize)>>, Vec<usize>)>, State)> = vec![];
        let mut s = self.root.clone();
        let (first, done) = self.follow(&mut s);
        assert!(!done);
        top.push((None, s));
        // The state with the most demands left comes first.
        let mut leaves = vec![0];
        while leaves.len() < 1000 {
            let at = (0..leaves.len()).max_by_key(|&i| Problem::unserved(&top[leaves[i]].1) as usize).unwrap();
            let node = leaves.swap_remove(at);
            let (d, next) = self.choose(&top[node].1.clone(), 90);
            let (mut steps, mut places) = (vec![], vec![]);
            for (t, follow, done) in next {
                steps.push(follow);
                places.push(if done { usize::MAX } else { top.len() });
                if !done {
                    leaves.push(top.len());
                    top.push((None, t));
                }
            }
            top[node].0 = Some((d, steps, places));
        }
        eprintln!("{} states after the first choices", leaves.len());
        let next = AtomicUsize::new(0);
        let found: Mutex<HashMap<usize, Tree>> = Mutex::new(HashMap::new());
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| loop {
                    let Some(&i) = leaves.get(next.fetch_add(1, Ordering::Relaxed)) else { return };
                    let tree = self.trim(&top[i].1, self.search(&top[i].1));
                    let mut found = found.lock().unwrap();
                    found.insert(i, tree);
                    if found.len() % 50 == 0 {
                        eprintln!("{} done", found.len());
                    }
                });
            }
        });
        fn build(
            i: usize,
            top: &[(Option<(usize, Vec<Vec<(Kind, usize)>>, Vec<usize>)>, State)],
            found: &mut HashMap<usize, Tree>,
        ) -> Tree {
            let Some((d, steps, places)) = &top[i].0 else { return found.remove(&i).unwrap() };
            let trees = steps.iter().zip(places).map(|(steps, &j)| {
                Problem::wrap(steps.clone(), if j == usize::MAX { Tree::End } else { build(j, top, found) })
            });
            Tree::Step(Kind::Branch, *d, trees.collect())
        }
        let mut found = found.into_inner().unwrap();
        let tree = Problem::wrap(first, build(0, &top, &mut found));
        eprintln!("{} steps before the last trim", size(&tree));
        self.trim(&self.root, tree)
    }

    /// Cuts off the parts with at most `most` steps. A part begins with the words of its state alone, so the steps before
    /// it that only narrowed the lists are done again if they are needed.
    fn cut(&self, s: &State, path: &mut Vec<usize>, narrowed: &mut Vec<(Kind, usize)>, tree: Tree, most: usize,
        parts: &mut Vec<(Vec<usize>, Tree)>) -> Tree {
        let n = size(&tree);
        if n <= most && n > 12 {
            let start = self.start(path);
            let again: Vec<(Kind, usize)> =
                narrowed.iter().copied().filter(|&(kind, d)| kind == Kind::Twice || start.served[d] == 0).collect();
            let tree = self.trim(&start, Problem::wrap(again, tree));
            assert!(self.check(&start, &tree));
            parts.push((path.clone(), tree));
            return Tree::Part(parts.len() - 1);
        }
        let Tree::Step(kind, d, trees) = tree else { return tree };
        let words = if kind == Kind::Branch { self.live(s, d) } else { vec![] };
        let next = self.step(s, kind, d);
        assert_eq!(next.len(), trees.len());
        let mut out = vec![];
        for (i, (s, t)) in next.iter().zip(trees).enumerate() {
            if kind == Kind::Branch { path.push(words[i]) } else { narrowed.push((kind, d)) }
            out.push(self.cut(s, path, narrowed, t, most, parts));
            if kind == Kind::Branch { path.pop(); } else { narrowed.pop(); }
        }
        Tree::Step(kind, d, out)
    }
}

fn size(tree: &Tree) -> usize {
    match tree {
        Tree::End => 0,
        Tree::Part(_) => 1,
        Tree::Step(_, _, trees) => 1 + trees.iter().map(size).sum::<usize>(),
    }
}

fn write(tree: &Tree, out: &mut Vec<usize>) {
    match tree {
        Tree::End => {}
        Tree::Part(i) => out.push(4 * i + 3),
        Tree::Step(kind, d, trees) => {
            out.push(4 * d + *kind as usize);
            trees.iter().for_each(|t| write(t, out));
        }
    }
}

/// A list of numbers with 13 bits each, for `Reuse.read 13`.
fn packed(name: &str, note: &str, numbers: &[usize]) -> String {
    let line = |ns: &[usize]| {
        let bits = ns.iter().map(|n| format!("{n:013b}")).collect::<String>();
        let bits = format!("{}1{bits}", "0".repeat((4 - (bits.len() + 1) % 4) % 4));
        let hex = (0..bits.len()).step_by(4).map(|i| format!("{:x}", u8::from_str_radix(&bits[i..i + 4], 2).unwrap()));
        format!("  0x{}", hex.collect::<String>())
    };
    let lines: Vec<String> = numbers.chunks(36).map(line).collect();
    format!("/-- {note} -/\ndef {name} : List Nat := read 13 [\n{}]\n", lines.join(",\n"))
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("a number")).collect();
    let [most, chunk] = args[..] else { panic!("PART and CHUNK") };
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let possible: HashSet<Word> = text.split_whitespace().map(|w| w.bytes().map(|b| b - b'0').collect()).collect();
    let (p, sure, open) = Problem::new(&possible);
    eprintln!("{} lists to refute", open.len());
    assert!(open.iter().all(|&i| (0..720).any(|k| p.own[i].has(k))) && p.words.len() == 1957);
    let tree = p.solve();
    assert!(p.check(&p.root, &tree));
    eprintln!("{} steps", size(&tree));
    let mut parts = vec![];
    let top = p.cut(&p.root, &mut vec![], &mut vec![], tree, most, &mut parts);
    let mut certificate = vec![];
    write(&top, &mut certificate);
    println!("sure {sure:?}\nparts {}\n", parts.len());
    print!("{}", packed("last", "The certificate that uses the known sets.", &certificate));
    // A theorem has several parts. The last start is the first state.
    let mut from = 0;
    let mut number = 0;
    while from < parts.len() {
        let (mut to, mut steps) = (from, 0);
        while to < parts.len() && (steps == 0 || steps + size(&parts[to].1) <= chunk) {
            steps += size(&parts[to].1);
            to += 1;
        }
        let starts: Vec<usize> = parts[from..to].iter().flat_map(|part| part.0.iter().copied().chain([0])).collect();
        let mut steps = vec![];
        parts[from..to].iter().rev().for_each(|part| write(&part.1, &mut steps));
        println!("\nchunk {number} {}", steps.len());
        print!("{}", packed(&format!("starts{number}"), "Words, with 0 after each set.", &starts));
        print!("{}", packed(&format!("steps{number}"), "The certificate.", &steps));
        from = to;
        number += 1;
    }
    eprintln!("{} parts in {number} theorems, {} steps after them", parts.len(), certificate.len());
}
