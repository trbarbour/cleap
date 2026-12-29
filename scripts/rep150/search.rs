//! Certificates for the search that keeps what it has refuted (step REP150, Cleap/Bridge/REP150Learn.lean).
//!
//! Nothing trusts this program: the kernel checks what it writes. It reads lines such as `012,034`, and searches for a table for
//! six fields that lacks these lists. For each line it writes a file with the renamings, and with a line for each lesson: its
//! words, a bar, and its certificate. If all lists of a line have four fields or more, the search is for tables whose fields are
//! named along their pairs. A table that it finds becomes a lesson without a certificate, "it isn't this one".
//!
//!     rustc -O -o /tmp/search150 scripts/rep150/search.rs
//!     /tmp/search150 WIDTH SCALE DIRECTORY TAG < lines.txt
//!
//! `WIDTH` is the number of demands that are tried before each step, and `SCALE` how much a filled demand counts. The Lean modules
//! were made by `write.py` from the shortest certificates for these pairs: 20 100, 40 200, 30 100, 12 300, 80 100, 40 60,
//! 150 200, 150 100, 80 150, 300 300.

use std::collections::HashMap;
use std::io::Read;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

type Word = Vec<u8>;
const FIELDS: u8 = 6;
/// A certificate with more steps than this is cut into lessons.
const LONG: usize = 900;

/// The words, by their numbers, and the demands, which have the numbers of the words `m` followed by `u`.
struct Problem {
    words: Vec<Word>,
    /// The words that serve a demand.
    row: Vec<Vec<usize>>,
    /// The demands that a word serves.
    asks: Vec<Vec<usize>>,
    /// How many words a demand has.
    quota: Vec<u8>,
    gone: Vec<usize>,
    /// The renamings that only exchange the absent lists, as maps of words. The first one does nothing.
    turns: Vec<Vec<usize>>,
}

impl Problem {
    fn new(gone: &[Word]) -> Problem {
        fn grow(w: &mut Word, out: &mut Vec<Word>) {
            out.push(w.clone());
            for x in 0..FIELDS {
                if !w.contains(&x) {
                    w.push(x);
                    grow(w, out);
                    w.pop();
                }
            }
        }
        let mut words = vec![];
        grow(&mut vec![], &mut words);
        let number: HashMap<Word, usize> = words.iter().cloned().zip(0..).collect();
        let n = words.len();
        let (mut row, mut asks) = (vec![vec![]; n], vec![vec![]; n]);
        for d in 1..n {
            let (m, u) = (words[d][0], &words[d][1..]);
            row[d].push(number[u]);
            for i in 0..=u.len() {
                row[d].push(number[&[&u[..i], &[m], &u[i..]].concat()]);
            }
            for &w in &row[d] {
                asks[w].push(d);
            }
        }
        let gone: Vec<usize> = gone.iter().map(|w| number[w]).collect();
        let mut quota = vec![1; n];
        quota[0] = 0;
        for &g in &gone {
            for &d in &asks[g] {
                quota[d] += 1;
            }
        }
        let mut turns = vec![(0..n).collect::<Vec<_>>()];
        for w in words
            .iter()
            .filter(|w| w.len() == FIELDS as usize && w.windows(2).any(|x| x[0] > x[1]))
        {
            let map: Vec<usize> = words
                .iter()
                .map(|u| number[&u.iter().map(|&x| w[x as usize]).collect::<Word>()])
                .collect();
            if gone.iter().all(|&g| gone.contains(&map[g])) {
                turns.push(map);
            }
        }
        Problem {
            words,
            row,
            asks,
            quota,
            gone,
            turns,
        }
    }
}

/// Which words are known, how often each demand is served, and how many reasons there are against each word.
struct State<'a> {
    p: &'a Problem,
    known: Vec<bool>,
    served: Vec<u8>,
    against: Vec<u32>,
}

impl<'a> State<'a> {
    /// The state with the empty word.
    fn new(p: &'a Problem) -> State<'a> {
        let n = p.words.len();
        let mut s = State {
            p,
            known: vec![false; n],
            served: vec![0; n],
            against: vec![0; n],
        };
        for &g in &p.gone {
            s.against[g] += 1;
        }
        s.add(0);
        s
    }
    fn add(&mut self, w: usize) {
        self.known[w] = true;
        for &d in &self.p.asks[w] {
            self.served[d] += 1;
            if self.served[d] == self.p.quota[d] {
                self.p.row[d].iter().for_each(|&v| self.against[v] += 1);
            }
        }
    }
    fn remove(&mut self, w: usize) {
        self.known[w] = false;
        for &d in &self.p.asks[w] {
            if self.served[d] == self.p.quota[d] {
                self.p.row[d].iter().for_each(|&v| self.against[v] -= 1);
            }
            self.served[d] -= 1;
        }
    }
}

/// Why there is no table: a lesson, or a demand and a reason for each of its words, or this is one.
enum Proof {
    Table,
    Lesson(usize),
    Demand(usize, Vec<(usize, Rc<Proof>)>),
}

struct Lesson {
    words: Vec<usize>,
    proof: Rc<Proof>,
    /// If it is another lesson with other names: that one, and the renaming.
    image: Option<(usize, usize)>,
}

struct Search<'a> {
    s: State<'a>,
    lessons: Vec<Lesson>,
    /// The lessons with each word, how many of their words are known, and those that forbid a word now.
    with: Vec<Vec<usize>>,
    count: Vec<usize>,
    forbid: Vec<Vec<usize>>,
    width: usize,
    scale: f64,
}

impl<'a> Search<'a> {
    fn new(p: &'a Problem, width: usize, scale: f64) -> Search<'a> {
        let n = p.words.len();
        Search {
            s: State::new(p),
            lessons: vec![],
            with: vec![vec![]; n],
            count: vec![],
            forbid: vec![vec![]; n],
            width,
            scale,
        }
    }
    fn missing(&self, l: usize) -> usize {
        *self.lessons[l].words.iter().find(|&&v| !self.s.known[v]).unwrap()
    }
    fn release(&mut self, v: usize, l: usize) {
        let i = self.forbid[v].iter().rposition(|&x| x == l).unwrap();
        self.forbid[v].swap_remove(i);
    }
    fn add(&mut self, w: usize) {
        self.s.add(w);
        for i in 0..self.with[w].len() {
            let l = self.with[w][i];
            self.count[l] += 1;
            let (c, n) = (self.count[l], self.lessons[l].words.len());
            if c == n {
                self.release(w, l);
            } else if c + 1 == n {
                let v = self.missing(l);
                self.forbid[v].push(l);
            }
        }
    }
    fn remove(&mut self, w: usize) {
        for i in 0..self.with[w].len() {
            let l = self.with[w][i];
            let (c, n) = (self.count[l], self.lessons[l].words.len());
            if c + 1 == n {
                let v = self.missing(l);
                self.release(v, l);
            }
            self.count[l] -= 1;
            if c == n {
                self.forbid[w].push(l);
            }
        }
        self.s.remove(w);
    }
    fn learn(&mut self, words: Vec<usize>, proof: Rc<Proof>, image: Option<(usize, usize)>) -> usize {
        let l = self.lessons.len();
        self.count.push(words.iter().filter(|&&w| self.s.known[w]).count());
        for &w in &words {
            self.with[w].push(l);
        }
        self.lessons.push(Lesson { words, proof, image });
        if self.count[l] + 1 == self.lessons[l].words.len() {
            let v = self.missing(l);
            self.forbid[v].push(l);
        }
        l
    }
    /// Whether the word is still possible.
    fn free(&self, v: usize) -> bool {
        !self.s.known[v] && self.s.against[v] == 0 && self.forbid[v].is_empty()
    }
    fn choices(&self, d: usize) -> Vec<usize> {
        self.s.p.row[d].iter().copied().filter(|&v| self.free(v)).collect()
    }
    /// How many ways there are to fill a demand, if it isn't full.
    fn ways(&self, d: usize) -> Option<usize> {
        let need = self.s.p.quota[d].saturating_sub(self.s.served[d]) as usize;
        if need == 0 {
            return None;
        }
        let c = self.s.p.row[d].iter().filter(|&&v| self.free(v)).count();
        Some(if c < need {
            0
        } else if c == need {
            1
        } else if need == 1 {
            c
        } else {
            c * (c - 1) / 2 + 1
        })
    }
    /// Adds all words that are forced. Whether this fails.
    fn force(&mut self, trail: &mut Vec<usize>) -> bool {
        let p = self.s.p;
        let mut todo: Vec<usize> = (1..p.row.len()).collect();
        loop {
            let mut next: Vec<usize> = vec![];
            for &d in &todo {
                match self.ways(d) {
                    Some(0) => return true,
                    Some(1) => {
                        for v in self.choices(d) {
                            if !self.free(v) {
                                return true;
                            }
                            self.add(v);
                            trail.push(v);
                            for &e in &p.asks[v] {
                                next.extend(p.row[e].iter().flat_map(|&x| &p.asks[x]));
                            }
                        }
                    }
                    _ => {}
                }
            }
            if next.is_empty() {
                return false;
            }
            next.sort();
            next.dedup();
            todo = next;
        }
    }
    fn open(&self) -> f64 {
        self.s
            .served
            .iter()
            .zip(&self.s.p.quota)
            .map(|(&n, &q)| q.saturating_sub(n) as f64)
            .sum()
    }
    /// The demand to go on with, if one is left: one that can't be filled or in one way only, or else the best of some that are
    /// tried.
    fn choose(&mut self) -> Option<usize> {
        let mut all: Vec<(usize, usize)> = (1..self.s.p.row.len()).filter_map(|d| self.ways(d).map(|c| (c, d))).collect();
        all.sort();
        let first = all.first()?;
        if first.0 < 2 {
            return Some(first.1);
        }
        let (here, mut best) = (self.open(), (f64::MAX, 0));
        for &(_, d) in all.iter().take(self.width) {
            let mut cost = 0.0;
            for v in self.choices(d) {
                let mut trail = vec![v];
                self.add(v);
                let fails = self.force(&mut trail);
                cost += if fails {
                    0.02
                } else {
                    (-(here - self.open()) / self.scale).exp2()
                };
                trail.iter().rev().for_each(|&v| self.remove(v));
                if cost >= best.0 {
                    break;
                }
            }
            if cost < best.0 {
                best = (cost, d);
            }
        }
        Some(best.1)
    }
    /// Adds the known words that are the reason why `v` isn't possible. Returns the lesson if there is one.
    fn reason(&self, v: usize, used: &mut Vec<usize>) -> Option<usize> {
        let p = self.s.p;
        if p.gone.contains(&v) {
            return None;
        }
        let new = |ws: &[usize]| -> Vec<usize> {
            ws.iter()
                .copied()
                .filter(|w| *w != v && self.s.known[*w] && !used.contains(w))
                .collect()
        };
        let full = p.asks[v]
            .iter()
            .filter(|&&d| self.s.served[d] == p.quota[d])
            .map(|&d| (new(&p.row[d]), None));
        let taught = self.forbid[v].iter().map(|&l| (new(&self.lessons[l].words), Some(l)));
        let (words, lesson) = full.chain(taught).min_by_key(|r| r.0.len()).unwrap();
        used.extend(words);
        lesson
    }
    /// Refutes the state: a set of known words that is enough, and the proof.
    fn refute(&mut self) -> (Vec<usize>, Rc<Proof>) {
        let p = self.s.p;
        let Some(d) = self.choose() else {
            let words: Vec<usize> = (0..p.words.len()).filter(|&w| self.s.known[w]).collect();
            let l = self.learn(words.clone(), Rc::new(Proof::Table), None);
            return (words, Rc::new(Proof::Lesson(l)));
        };
        let (mut kids, mut used): (Vec<(usize, Rc<Proof>)>, Vec<usize>) = (vec![], vec![]);
        used.extend(p.row[d].iter().filter(|&&v| self.s.known[v]));
        for v in self.choices(d) {
            self.add(v);
            let (words, proof) = self.refute();
            self.remove(v);
            if !words.contains(&v) {
                return (words, proof);
            }
            for w in words {
                if w != v && !used.contains(&w) {
                    used.push(w);
                }
            }
            kids.push((v, proof));
        }
        for &v in &p.row[d] {
            if !self.s.known[v] && !kids.iter().any(|k| k.0 == v) {
                if let Some(l) = self.reason(v, &mut used) {
                    kids.push((v, Rc::new(Proof::Lesson(l))));
                }
            }
        }
        let proof = Rc::new(Proof::Demand(d, kids));
        let l = self.learn(used.clone(), proof, None);
        let proof = Rc::new(Proof::Lesson(l));
        let sorted = |mut ws: Vec<usize>| {
            ws.sort();
            ws
        };
        let mut seen = vec![sorted(used.clone())];
        for t in 1..p.turns.len() {
            let words = sorted(used.iter().map(|&w| p.turns[t][w]).collect());
            if !seen.contains(&words) {
                seen.push(words.clone());
                self.learn(words, proof.clone(), Some((l, t)));
            }
        }
        (used, proof)
    }
}

/// Writes the certificates of the lessons that are needed.
struct Writer<'a> {
    lessons: &'a [Lesson],
    s: State<'a>,
    /// The product of two renamings.
    product: Vec<Vec<usize>>,
    uses: Vec<usize>,
    size: Vec<usize>,
    place: Vec<Option<usize>>,
    out: Vec<(Vec<usize>, Vec<usize>)>,
}

impl<'a> Writer<'a> {
    fn new(p: &'a Problem, lessons: &'a [Lesson]) -> Writer<'a> {
        let find = |a: &Vec<usize>, b: &Vec<usize>| {
            p.turns
                .iter()
                .position(|t| t.iter().zip(b).all(|(x, &y)| *x == a[y]))
                .unwrap()
        };
        let product = p.turns.iter().map(|a| p.turns.iter().map(|b| find(a, b)).collect()).collect();
        let n = lessons.len();
        Writer {
            lessons,
            s: State::new(p),
            product,
            uses: vec![0; n],
            size: vec![0; n],
            place: vec![None; n],
            out: vec![],
        }
    }
    fn original(&self, mut l: usize, mut turn: usize) -> (usize, usize) {
        while let Some((l0, t)) = self.lessons[l].image {
            turn = self.product[turn][t];
            l = l0;
        }
        (l, turn)
    }
    /// The lessons in a proof, each as often as it is there, and the number of demands.
    fn parts(&self, l: usize) -> (Vec<usize>, usize) {
        let (mut todo, mut found, mut steps) = (vec![self.lessons[l].proof.clone()], vec![], 0);
        while let Some(t) = todo.pop() {
            match &*t {
                Proof::Table => {}
                Proof::Lesson(m) => found.push(self.original(*m, 0).0),
                Proof::Demand(_, kids) => {
                    steps += 1;
                    todo.extend(kids.iter().map(|k| k.1.clone()));
                }
            }
        }
        (found, steps)
    }
    fn count(&mut self, root: usize) {
        let (mut todo, mut seen) = (vec![root], vec![root]);
        while let Some(l) = todo.pop() {
            for m in self.parts(l).0 {
                self.uses[m] += 1;
                if self.uses[m] == 1 {
                    seen.push(m);
                    todo.push(m);
                }
            }
        }
        seen.sort();
        for l in seen {
            let (found, steps) = self.parts(l);
            self.size[l] = steps
                + found
                    .iter()
                    .map(|&m| if self.kept(m) { 1 } else { self.size[m] })
                    .sum::<usize>();
        }
    }
    /// Whether the lesson gets its own certificate. The others are written where they are used.
    fn kept(&self, l: usize) -> bool {
        matches!(*self.lessons[l].proof, Proof::Table) || self.size[l] > 1 && (self.uses[l] > 1 || self.size[l] > LONG)
    }
    fn lesson(&mut self, l: usize) -> usize {
        if let Some(i) = self.place[l] {
            return i;
        }
        let start = State::new(self.s.p);
        let outer = std::mem::replace(&mut self.s, start);
        let mut words: Vec<usize> = self.lessons[l].words.iter().copied().filter(|&w| w != 0).collect();
        words.iter().for_each(|&w| self.s.add(w));
        let mut steps = vec![];
        self.write(&self.lessons[l].proof.clone(), 0, &mut steps);
        self.s = outer;
        words.sort();
        self.out.push((words, steps));
        self.place[l] = Some(self.out.len() - 1);
        self.out.len() - 1
    }
    fn write(&mut self, proof: &Rc<Proof>, turn: usize, out: &mut Vec<usize>) {
        let p = self.s.p;
        match &**proof {
            Proof::Table => {}
            Proof::Lesson(m) => {
                let (l, turn) = self.original(*m, turn);
                if self.kept(l) {
                    out.push(2 * (self.lesson(l) * p.turns.len() + turn) + 1);
                } else {
                    self.write(&self.lessons[l].proof.clone(), turn, out);
                }
            }
            Proof::Demand(d, kids) => {
                let kid = |v: usize| kids.iter().find(|k| p.turns[turn][k.0] == v);
                if let Some(k) = kids.iter().find(|k| self.s.known[p.turns[turn][k.0]]) {
                    return self.write(&k.1, turn, out);
                }
                let d = p.turns[turn][*d];
                out.push(2 * d);
                for &v in &p.row[d] {
                    if !self.s.known[v] && self.s.against[v] == 0 {
                        self.s.add(v);
                        self.write(&kid(v).unwrap().1, turn, out);
                        self.s.remove(v);
                    }
                }
            }
        }
    }
}

fn joined(ns: &[usize]) -> String {
    ns.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(" ")
}

fn run(line: &str, width: usize, scale: f64) -> (usize, String) {
    let gone: Vec<Word> = line.split(',').map(|l| l.bytes().map(|b| b - b'0').collect()).collect();
    let mut p = Problem::new(&gone);
    let named = gone.iter().all(|g| g.len() > 3);
    if named {
        p.turns.truncate(1);
    }
    let mut search = Search::new(&p, width, scale);
    if named {
        let pairs = (0..p.words.len()).filter(|&w| p.words[w].len() == 2 && p.words[w][0] < p.words[w][1]);
        pairs.for_each(|w| search.add(w));
    }
    let (_, proof) = search.refute();
    let Proof::Lesson(root) = &*proof else { unreachable!() };
    let mut w = Writer::new(&p, &search.lessons);
    let root = w.original(*root, 0).0;
    w.count(root);
    w.lesson(root);
    let mut text = format!("gone {line}\n");
    let all = p.words.iter().position(|w| *w == (0..FIELDS).collect::<Word>()).unwrap();
    for t in &p.turns[1..] {
        let to = &p.words[t[all]];
        let swaps: Vec<String> = (0..FIELDS)
            .filter(|&a| a < to[a as usize])
            .map(|a| format!("{a}{}", to[a as usize]))
            .collect();
        text += &format!("turn {}\n", swaps.join(" "));
    }
    for (words, steps) in &w.out {
        text += &format!("{}|{}\n", joined(words), joined(steps));
    }
    (w.out.iter().map(|x| x.1.len()).sum(), text)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (width, scale) = (args[1].parse().unwrap(), args[2].parse().unwrap());
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let lines: Vec<&str> = text.split_whitespace().collect();
    let (next, total) = (AtomicUsize::new(0), Mutex::new(0));
    std::thread::scope(|scope| {
        for _ in 0..4 {
            let work = || {
                while let Some(line) = lines.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let (steps, text) = run(line, width, scale);
                    std::fs::write(format!("{}/{line}.{}.txt", args[3], args[4]), text).unwrap();
                    println!("{line} {steps}");
                    *total.lock().unwrap() += steps;
                }
            };
            std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn_scoped(scope, work)
                .unwrap();
        }
    });
    println!("total {}", total.lock().unwrap());
}
