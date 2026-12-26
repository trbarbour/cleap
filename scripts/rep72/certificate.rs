// Step REP72: find the certificates in Cleap/Tests/REP72Six.lean and Cleap/Tests/REP72Seven.lean. Nothing relies on this
// program: a wrong certificate makes the check in Lean fail. It can't make it accept a wrong refutation.
//
//     rustc -O -o /tmp/certificate scripts/rep72/certificate.rs
//     /tmp/certificate six                  # 15 s
//     /tmp/certificate seven                # 2 min
//     /tmp/certificate tables 4 4 ''        # all tables for four letters
//
// It prints the items of a module as they are there. The search looks for a word for each demand (a letter `m`, a word
// without it). It takes a demand with one possible word at once. Otherwise it tries the open demands and keeps the one after
// whose words the most is settled. When a branch fails, only the words that the failure needs are kept. If the branch was
// long, these words are remembered as refuted. A later branch ends if it has them under any names of the letters, in either
// direction. At the end only the refuted sets that are used stay, each before its uses.

use std::collections::HashMap;

type Word = Vec<u8>;

struct Problem {
    letters: usize,
    words: Vec<Word>,
    index: HashMap<Word, usize>,
    demands: Vec<Word>,          // the letter, then the word without it
    serves: Vec<Vec<usize>>,     // for each demand the words that serve it
    demands_of: Vec<Vec<usize>>, // for each word the demands that it serves
    maps: Vec<(Word, bool, Vec<usize>)>, // names for the letters, whether backwards, and what each word becomes
}

fn permutations(n: u8) -> Vec<Word> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut all = vec![];
    for p in permutations(n - 1) {
        for i in 0..=p.len() {
            let mut q = p.clone();
            q.insert(i, n - 1);
            all.push(q);
        }
    }
    all.sort();
    all
}

/// All words of at most `long` letters, and all demands whose letter and word have at most `long` together.
fn problem(letters: usize, long: usize) -> Problem {
    let mut words: Vec<Word> = vec![vec![]];
    let mut next = 0;
    while next < words.len() {
        for c in 0..letters as u8 {
            if words[next].len() < long && !words[next].contains(&c) {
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
    for m in 0..letters as u8 {
        for u in words.iter().filter(|u| u.len() < long && !u.contains(&m)) {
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
    let mut maps = vec![];
    for p in permutations(letters as u8) {
        for back in [false, true] {
            let image = |w: &Word| {
                let mut v: Word = w.iter().map(|&c| p[c as usize]).collect();
                if back {
                    v.reverse();
                }
                index[&v]
            };
            maps.push((p.clone(), back, words.iter().map(image).collect()));
        }
    }
    Problem { letters, words, index, demands, serves, demands_of, maps }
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
    options: Vec<usize>,                // open words for each demand
    server: Vec<Option<usize>>,         // the word that serves a demand
    time: Vec<usize>,                   // when a word was taken; 0 for the words at the start
    trail: Vec<(Option<usize>, usize)>, // the demand (none for a choice) and its word
    now: usize,
}

#[derive(Clone)]
enum Tree {
    Demand(usize, Vec<Tree>), // a child for each word that shares no demand with those that are there
    Use(usize, usize),        // a refuted set, and the map
    Table,                    // all demands are served
}

/// Words that no table has, and why. A set from another module has no tree.
struct Refuted {
    words: Vec<usize>,
    tree: Option<Tree>,
}

struct Settings {
    look: usize,  // how many open demands are tried
    slope: f64,   // how fast the estimate falls with the words that are settled
    short: usize, // a refutation of fewer steps isn't remembered
    probe: usize, // for how many of the best demands the children are compared with the refuted sets
}

fn size(t: &Tree) -> usize {
    match t {
        Tree::Demand(_, children) => 1 + children.iter().map(size).sum::<usize>(),
        Tree::Use(..) | Tree::Table => 4,
    }
}

type Reason = (Tree, Vec<bool>); // a refutation, and the words that it needs

impl Problem {
    /// The state with some words, and a demand that is left without a word, if there is one.
    fn start(&self, words: &[usize]) -> (State, Option<usize>) {
        let mut s = State {
            status: vec![Status::Open; self.words.len()],
            options: self.serves.iter().map(Vec::len).collect(),
            server: vec![None; self.demands.len()],
            time: vec![0; self.words.len()],
            trail: vec![],
            now: 0,
        };
        let mut queue = vec![];
        for &w in words {
            assert!(self.take(&mut s, &mut queue, None, w).is_none(), "the start fails at once");
            s.time[w] = 0;
        }
        s.trail.clear();
        let failed = self.settle(&mut s, queue);
        (s, failed)
    }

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
            if !by.iter().any(|&w| needed[w]) {
                needed[*by.iter().min_by_key(|&&w| s.time[w]).expect("excluded by some word")] = true;
            }
        }
    }

    /// Put the forced words since `from` in front of the tree, as far as they are needed.
    fn wrap(&self, s: &State, from: usize, (mut tree, mut needed): Reason) -> Reason {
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

    /// The refutation of a state in which a demand has no word.
    fn dead(&self, s: &State, from: usize, d: usize) -> Reason {
        let mut needed = vec![false; self.words.len()];
        self.blame(s, d, usize::MAX, &[], &mut needed);
        self.wrap(s, from, (Tree::Demand(d, vec![]), needed))
    }

    /// A refuted set that is there, the smallest.
    fn known(&self, s: &State, refuted: &[Refuted]) -> Option<(usize, usize)> {
        let mut best: Option<(usize, usize)> = None;
        for (i, r) in refuted.iter().enumerate().rev() {
            if best.is_none_or(|(b, _)| r.words.len() < refuted[b].words.len()) {
                let there = |m: &(Word, bool, Vec<usize>)| r.words.iter().all(|&w| s.status[m.2[w]] == Status::In);
                if let Some(m) = self.maps.iter().position(there) {
                    best = Some((i, m));
                }
            }
        }
        best
    }

    fn refute(&self, s: &State, from: usize, set: &Settings, refuted: &mut Vec<Refuted>) -> Reason {
        if let Some((i, m)) = self.known(s, refuted) {
            let mut needed = vec![false; self.words.len()];
            refuted[i].words.iter().for_each(|&w| needed[self.maps[m].2[w]] = true);
            return self.wrap(s, from, (Tree::Use(i, m), needed));
        }
        let mut open: Vec<usize> = (0..self.demands.len()).filter(|&d| s.server[d].is_none()).collect();
        if open.is_empty() {
            let needed = (0..self.words.len()).map(|w| s.time[w] > 0).collect();
            return self.wrap(s, from, (Tree::Table, needed));
        }
        open.sort_by_key(|&d| s.options[d]);
        let guess = |t: &State| (-((t.trail.len() - s.trail.len()) as f64) / set.slope).exp2() * 1000.0;
        let mut rows = vec![];
        for &d in open.iter().take(set.look) {
            let mut row = vec![];
            for &w in self.serves[d].iter().filter(|&&w| s.status[w] == Status::Open) {
                let (mut t, mut queue) = (s.clone(), vec![]);
                let failed = self.take(&mut t, &mut queue, None, w).or_else(|| self.settle(&mut t, queue));
                row.push((w, t, failed));
            }
            let score: f64 = row
                .iter()
                .map(|(_, t, f)| if f.is_none() { guess(t) } else { (t.trail.len() - s.trail.len()) as f64 / 1000.0 })
                .sum();
            rows.push((score, d, row));
        }
        rows.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
        let mut chosen = (f64::MAX, 0);
        for (i, (_, _, row)) in rows.iter().take(set.probe).enumerate() {
            let open = row.iter().filter(|(_, _, f)| f.is_none());
            let score = open.map(|(_, t, _)| if self.known(t, refuted).is_some() { 1.0 } else { guess(t) }).sum();
            if score < chosen.0 {
                chosen = (score, i);
            }
        }
        let (_, demand, branches) = rows.swap_remove(chosen.1);
        drop(rows);
        let here = s.trail.len();
        // First the children that fail or are nearly settled: what they show may help with the others.
        let mut order: Vec<usize> = (0..branches.len()).collect();
        order.sort_by_key(|&i| (branches[i].2.is_none(), std::cmp::Reverse(branches[i].1.trail.len())));
        let mut children: Vec<Option<Reason>> = branches.iter().map(|_| None).collect();
        for i in order {
            let (w, t, failed) = &branches[i];
            let (mut tree, needed) = match failed {
                Some(d) => self.dead(t, here + 1, *d),
                None => self.refute(t, here + 1, set, refuted),
            };
            if !needed[*w] {
                return self.wrap(s, from, (tree, needed)); // the choice doesn't matter
            }
            if size(&tree) >= set.short {
                self.remember(tree, &needed, refuted);
                tree = Tree::Use(refuted.len() - 1, 0);
            }
            children[i] = Some((tree, needed));
        }
        let mut needed = vec![false; self.words.len()];
        let (mut kept, mut trees) = (vec![], vec![]);
        for ((w, _, _), child) in branches.iter().zip(children) {
            let (tree, mut more) = child.unwrap();
            more[*w] = false;
            needed.iter_mut().zip(more).for_each(|(n, m)| *n |= m);
            kept.push(*w);
            trees.push(tree);
        }
        self.blame(s, demand, usize::MAX, &kept, &mut needed);
        self.wrap(s, from, (Tree::Demand(demand, trees), needed))
    }

    fn remember(&self, tree: Tree, needed: &[bool], refuted: &mut Vec<Refuted>) {
        let mut words: Vec<usize> = (0..self.words.len()).filter(|&w| needed[w]).collect();
        words.sort_by_key(|&w| std::cmp::Reverse(self.words[w].len()));
        refuted.push(Refuted { words, tree: Some(tree) });
    }

    /// The place of a word in alphabetic order.
    fn rank(&self, w: &[u8]) -> usize {
        let long = self.words.last().unwrap().len();
        let mut sizes = vec![1; long + 1]; // how many words begin with so many given letters
        for k in (0..long).rev() {
            sizes[k] = 1 + (self.letters - k) * sizes[k + 1];
        }
        let before = |i: usize| w[..i].iter().filter(|&&y| y < w[i]).count();
        (0..w.len()).map(|i| 1 + (w[i] as usize - before(i)) * sizes[i + 1]).sum()
    }
}

/// The start of a six-letter class, from the middle letters of its triples in alphabetic order. One word for each triple is
/// enough: the other direction follows.
fn triples(p: &Problem, letters: usize, middles: &str) -> Vec<usize> {
    let mut words: Vec<usize> = (0..p.letters as u8).map(|c| p.index[&vec![c]]).collect();
    let mut middles = middles.bytes().map(|b| b - b'a');
    for x in 0..letters as u8 {
        for y in x + 1..letters as u8 {
            for z in y + 1..letters as u8 {
                if let Some(m) = middles.next() {
                    let ends: Word = [x, y, z].iter().copied().filter(|&c| c != m).collect();
                    words.push(p.index[&vec![ends[0], m, ends[1]]]);
                }
            }
        }
    }
    words
}

/// The tables with a given start, as the certificate for `tables` in Lean.
fn all_tables(letters: usize, long: usize, middles: &str, set: &Settings) {
    let p = problem(letters, long);
    let bad = BAD.iter().map(|m| triples(&p, 4, m).into_iter().filter(|&w| p.words[w].len() > 1).collect());
    // For whole words the refuted sets aren't needed: a wrong triple fails at once.
    let mut refuted: Vec<Refuted> =
        if long < letters { bad.map(|words| Refuted { words, tree: None }).collect() } else { vec![] };
    let given = refuted.len();
    let set = Settings { short: usize::MAX, ..*set };
    let (s, failed) = p.start(&triples(&p, letters, middles));
    assert!(failed.is_none());
    let (tree, needed) = p.refute(&s, 0, &set, &mut refuted);
    p.remember(tree, &needed, &mut refuted);
    print(&p, &refuted, given, 4, &[given]);
}

const BAD: [&str; 3] = ["aacb", "aacc", "aacd"]; // four letters
const HARD: [&str; 9] = [
    "aaaaaaaaaabbcbdfefee",
    "aaaaaaaaaabcfedbdcef",
    "aaabaacaffdefbdecdef",
    "aabfacfedadefdbedcef",
    "aaaaaaaaaabbcbdecfff",
    "aaaaaaaaaabbbbbbcdfe",
    "aaaaaaaaaabbbbbbcdef",
    "aaaaaaaaaabbbbbbcccd",
    "aabbaccddabefefbefcd",
];
const STAGES: [(usize, &str); 15] = [
    (6, "aabbaccdffdefedbedcf"),
    (6, "aaabaacadebcfdffefff"),
    (6, "aaabaacadebbfbffcfff"),
    (6, "aaabaacadfbefefeefee"),
    (6, "aaabaacadebcfeffdfff"),
    (5, "abedcacbde"),
    (5, "aabacededd"),
    (5, "aabacdbeee"),
    (5, "aaaaaabced"),
    (5, "aaaaaabcde"),
    (5, "aaaaaabbbc"),
    (4, "abdc"),
    (4, "abcd"),
    (4, "aaab"),
    (0, ""),
];

/// Refute one start after the other. Returns where the answers are.
fn refute_all(p: &Problem, goals: &[(usize, &str)], set: &Settings, refuted: &mut Vec<Refuted>) -> Vec<usize> {
    let mut tops = vec![];
    for &(letters, middles) in goals {
        let (s, failed) = p.start(&triples(p, letters, middles));
        let (tree, needed) = match failed {
            Some(d) => p.dead(&s, 0, d),
            None => p.refute(&s, 0, set, refuted),
        };
        p.remember(tree, &needed, refuted);
        tops.push(refuted.len() - 1);
        let items = items(p, refuted, &tops);
        let steps: usize = items.iter().map(|(_, cert, _)| cert.len()).sum();
        eprintln!("{letters} letters {middles}: {} items, {steps} numbers so far", items.len());
    }
    tops
}

fn count(t: &Tree, uses: &mut [usize]) {
    match t {
        Tree::Demand(_, children) => children.iter().for_each(|c| count(c, uses)),
        Tree::Use(i, _) => uses[*i] += 1,
        Tree::Table => {}
    }
}

type Item = (usize, Vec<usize>, Vec<(usize, usize)>); // the refuted set, the certificate, and which sets it uses

/// The refuted sets that are used, in order. A set that is used once under its own names becomes part of its user.
fn items(p: &Problem, refuted: &[Refuted], tops: &[usize]) -> Vec<Item> {
    let mut uses = vec![0; refuted.len()];
    let mut own = vec![true; refuted.len()];
    let mut live = vec![false; refuted.len()];
    tops.iter().for_each(|&t| live[t] = true);
    fn renamed(t: &Tree, own: &mut [bool]) {
        match t {
            Tree::Demand(_, children) => children.iter().for_each(|c| renamed(c, own)),
            Tree::Use(i, m) => own[*i] &= *m == 0,
            Tree::Table => {}
        }
    }
    for i in (0..refuted.len()).rev() {
        if let (true, Some(tree)) = (live[i], &refuted[i].tree) {
            count(tree, &mut uses);
            renamed(tree, &mut own);
            (0..i).for_each(|j| live[j] |= uses[j] > 0);
        }
    }
    let part = |i: usize| uses[i] == 1 && own[i] && !tops.contains(&i) && refuted[i].tree.is_some();
    fn write(p: &Problem, r: &[Refuted], part: &dyn Fn(usize) -> bool, t: &Tree, item: &mut Item) {
        match t {
            Tree::Demand(d, children) => {
                item.1.push(p.rank(&p.demands[*d]));
                children.iter().for_each(|c| write(p, r, part, c, item));
            }
            Tree::Table => item.1.push(1),
            Tree::Use(i, _) if part(*i) => write(p, r, part, r[*i].tree.as_ref().unwrap(), item),
            Tree::Use(i, m) => {
                item.1.push(0);
                item.2.push((*i, *m));
            }
        }
    }
    let mut all = vec![];
    for i in (0..refuted.len()).filter(|&i| live[i] && !part(i)) {
        if let Some(tree) = &refuted[i].tree {
            let mut item = (i, vec![], vec![]);
            write(p, refuted, &part, tree, &mut item);
            all.push(item);
        }
    }
    all
}

/// Numbers of `bits` bits each as numbers in Lean, some in each line, after a first digit 1.
fn lines(numbers: &[usize], bits: usize, per_line: usize) -> String {
    let digits = bits / 4;
    let line = |row: &[usize]| format!("0x1{}", row.iter().map(|n| format!("{n:0digits$x}")).collect::<String>());
    numbers.chunks(per_line).map(line).collect::<Vec<_>>().join(",\n    ")
}

/// The items for the answers `tops`. The first `given` sets come from elsewhere, for the letters before `before` only.
fn print(p: &Problem, refuted: &[Refuted], given: usize, before: usize, tops: &[usize]) {
    let items = items(p, refuted, tops);
    let place: HashMap<usize, usize> = items.iter().enumerate().map(|(k, (i, _, _))| (*i, k)).collect();
    for (k, (i, cert, uses)) in items.iter().enumerate() {
        let mut letters = vec![];
        for &w in &refuted[*i].words {
            letters.extend(p.words[w].iter().map(|&c| c as usize + 1));
            letters.push(0);
        }
        println!("  {}start := wordsOf [{}],", "{ ", lines(&letters, 4, 60));
        println!("    cert := read 12 [\n    {}],", lines(cert, 12, 36));
        let mut text = String::from("    uses := [");
        let mut width = text.len();
        for (n, (j, m)) in uses.iter().enumerate() {
            let (names, back, _) = &p.maps[*m];
            let (at, names) = if *j < given { (k + j, &names[..before]) } else { (k - 1 - place[j], &names[..]) };
            let one = format!("({at}, {names:?}, {back})");
            if n > 0 {
                text += if width + one.len() > 114 { ",\n      " } else { ", " };
                width = if width + one.len() > 114 { 6 } else { width + 2 };
            }
            width += one.len();
            text += &one;
        }
        println!("{text}] {}{}", "}", if k + 1 < items.len() { "," } else { "]" });
    }
    let answers: Vec<usize> = tops.iter().map(|t| place[t]).collect();
    eprintln!("the answers are the items {answers:?}");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let set = Settings { look: 60, slope: 20.0, short: 12, probe: 8 };
    match args[1].as_str() {
        "tables" => return all_tables(args[2].parse().unwrap(), args[3].parse().unwrap(), &args[4], &set),
        "six" | "seven" => {}
        _ => panic!("six, seven or tables"),
    }
    let six = problem(6, 6);
    let mut refuted = vec![];
    let hard: Vec<(usize, &str)> = BAD.iter().map(|m| (4, *m)).chain(HARD.iter().map(|m| (6, *m))).collect();
    let tops = refute_all(&six, &hard, &set, &mut refuted);
    if args[1] == "six" {
        print(&six, &refuted, 0, 6, &tops);
        return;
    }
    let seven = problem(7, 3);
    let given = tops.iter().map(|&t| refuted[t].words.iter().map(|&w| seven.index[&six.words[w]]).collect());
    let mut refuted: Vec<Refuted> = given.map(|words| Refuted { words, tree: None }).collect();
    let tops = refute_all(&seven, &STAGES, &set, &mut refuted);
    print(&seven, &refuted, hard.len(), 6, &tops);
}
