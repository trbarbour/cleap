//! Certificates for step REP219: all tables for six fields that lack just `0, 1, 2` and one of some other lists `q`.
//!
//! This is the program of step REP194 with `starve` and `divide` of step REP207, and one change: where the search finds a table, it writes this
//! table down and goes on as if the table were refuted. So the certificate of a list `q` has an end for each case: a refutation, or a table.
//! What is learnt below a table isn't kept as a lesson.
//!
//! Nothing trusts this program: the kernel checks what it writes (Cleap/Bridge/REP219Listed.lean).
//!
//!     rustc --edition 2021 -O -C target-cpu=native -o /tmp/search219 scripts/rep219/search.rs
//!     ulimit -s unlimited
//!     /tmp/search219 1000 70 2 4 12 2 0 1 < scripts/rep219/lists.txt > lessons.txt    # 30 seconds
//!     python3 scripts/rep219/write.py lessons.txt
//!
//! The arguments are those of step REP194.
use std::collections::HashMap;
use std::io::Read;
use std::rc::Rc;

const N: usize = 1957;
const W: usize = N / 64 + 1;
type Word = Vec<u8>;

#[derive(Clone, Copy, PartialEq)]
struct Bits([u64; W]);
impl Bits {
    const NONE: Bits = Bits([0; W]);
    fn has(&self, i: usize) -> bool { self.0[i / 64] >> (i % 64) & 1 == 1 }
    fn set(&mut self, i: usize) { self.0[i / 64] |= 1 << (i % 64) }
    fn clear(&mut self, i: usize) { self.0[i / 64] &= !(1 << (i % 64)) }
    fn join(&mut self, o: &Bits) { for i in 0..W { self.0[i] |= o.0[i] } }
    fn meets(&self, o: &Bits) -> bool { (0..W).any(|i| self.0[i] & o.0[i] != 0) }
    fn list(&self) -> Vec<usize> { (0..N).filter(|&i| self.has(i)).collect() }
}

/// The words by their numbers, and the demands, which have the numbers of the words `m` followed by `u`.
struct Problem {
    words: Vec<Word>, number: HashMap<Word, usize>, row: Vec<Vec<usize>>, asks: Vec<Vec<usize>>,
    /// The twelve symmetries: any order of the names 3, 4 and 5, and reading backwards with 0 and 2 exchanged. As maps of words and of
    /// demands. The first one does nothing.
    turns: Vec<(Vec<usize>, Vec<usize>)>, product: Vec<Vec<usize>>, inverse: Vec<usize>,
}
impl Problem {
    fn new() -> Problem {
        fn grow(w: &mut Word, out: &mut Vec<Word>) {
            out.push(w.clone());
            for x in 0..6 { if !w.contains(&x) { w.push(x); grow(w, out); w.pop(); } }
        }
        let mut words = vec![];
        grow(&mut vec![], &mut words);
        let number: HashMap<Word, usize> = words.iter().cloned().zip(0..).collect();
        let (mut row, mut asks) = (vec![vec![]; N], vec![vec![]; N]);
        for d in 1..N {
            let (m, u) = (words[d][0], &words[d][1..]);
            row[d].push(number[u]);
            for i in 0..=u.len() { row[d].push(number[&[&u[..i], &[m], &u[i..]].concat()]); }
            for &w in &row[d] { asks[w].push(d); }
        }
        let mut turns: Vec<(Vec<usize>, Vec<usize>)> = vec![];
        for back in [false, true] {
            for t in [[3, 4, 5], [3, 5, 4], [4, 3, 5], [4, 5, 3], [5, 3, 4], [5, 4, 3]] {
                let name = |x: u8| if x > 2 { t[x as usize - 3] } else if back { 2 - x } else { x };
                let go = |w: &[u8]| { let mut v: Word = w.iter().map(|&x| name(x)).collect(); if back { v.reverse() } v };
                turns.push((words.iter().map(|w| number[&go(w)]).collect(),
                    words.iter().map(|w| if w.is_empty() { 0 } else { number[&[vec![name(w[0])], go(&w[1..])].concat()] }).collect()));
            }
        }
        let find = |f: Vec<usize>| turns.iter().position(|t| t.0 == f).unwrap();
        let product: Vec<Vec<usize>> = turns.iter().map(|a| turns.iter().map(|b| find((0..N).map(|w| a.0[b.0[w]]).collect())).collect()).collect();
        let inverse = product.iter().map(|r| r.iter().position(|&x| x == 0).unwrap()).collect();
        Problem { words, number, row, asks, turns, product, inverse }
    }
}

enum Proof { Lesson(usize), Demand(usize, Vec<(usize, Rc<Proof>)>) }
/// Why a state fails: words that are enough, the demands that count, the proof, and its size.
struct Why { need: Bits, touch: Bits, proof: Rc<Proof>, size: usize, table: bool }
struct Lesson { words: Bits, len: usize, touch: Bits, proof: Rc<Proof>, only: Option<usize>, size: usize, image: Option<(usize, usize)>, table: bool }

/// How many words each demand still needs and can still have, and which words are possible.
#[derive(Clone)]
struct State { need: [i8; N], can: [i8; N], free: [bool; N] }
impl State {
    fn drop(&mut self, p: &Problem, w: usize, todo: &mut Vec<usize>) {
        self.free[w] = false;
        for &d in &p.asks[w] {
            self.can[d] -= 1;
            if self.need[d] > 0 && self.can[d] <= self.need[d] { todo.push(d) }
        }
    }
    fn put(&mut self, p: &Problem, w: usize, todo: &mut Vec<usize>) {
        self.drop(p, w, todo);
        for &d in &p.asks[w] {
            self.need[d] -= 1;
            if self.need[d] == 0 { for &v in &p.row[d] { if self.free[v] { self.drop(p, v, todo) } } }
        }
    }
    /// Adds the forced words. A demand that can't be met, if there is one.
    fn force(&mut self, p: &Problem, todo: &mut Vec<usize>, log: &mut Vec<(usize, usize)>) -> Option<usize> {
        let mut i = 0;
        for &d in todo.iter() { if self.need[d] > 0 && self.can[d] < self.need[d] { return Some(d) } }
        while i < todo.len() {
            let d = todo[i];
            i += 1;
            if self.need[d] <= 0 { continue }
            if self.can[d] < self.need[d] { return Some(d) }
            if self.can[d] == 1 && self.need[d] == 1 {
                let w = *p.row[d].iter().find(|&&v| self.free[v]).unwrap();
                log.push((d, w));
                let m = todo.len();
                self.put(p, w, todo);
                for &e in &todo[m..] { if self.need[e] > 0 && self.can[e] < self.need[e] { return Some(e) } }
            }
        }
        todo.clear();
        None
    }
}

struct Search<'a> {
    p: &'a Problem,
    gone: [usize; 2],
    quota: Vec<usize>,
    /// The words that serve a demand, and when a word was added.
    by: Vec<Vec<usize>>,
    at: Vec<usize>,
    depth: usize,
    lessons: Vec<Lesson>,
    with: Vec<Vec<usize>>,
    count: Vec<usize>,
    forbid: Vec<Vec<usize>>,
    width: usize,
    scale: f64,
    small: usize,
    nodes: usize,
    index: usize,
    /// How many symmetries are used, and from which size on.
    turns: usize,
    wide: usize,
    /// How many demands are tried with the lessons too.
    look: usize,
    /// The lessons that are tables.
    tables: Vec<usize>,
}

impl<'a> Search<'a> {
    fn missing(&self, l: usize) -> usize {
        self.lessons[l].words.list().into_iter().find(|&v| self.at[v] == usize::MAX).unwrap()
    }
    fn release(&mut self, v: usize, l: usize) {
        let i = self.forbid[v].iter().rposition(|&x| x == l).unwrap();
        self.forbid[v].swap_remove(i);
    }
    /// Adds a word. The words that a lesson forbids from now on, and a lesson that is complete.
    fn push(&mut self, w: usize, new: &mut Vec<usize>) -> Option<usize> {
        self.at[w] = self.depth;
        self.depth += 1;
        for &d in &self.p.asks[w] { self.by[d].push(w) }
        let mut full = None;
        for i in 0..self.with[w].len() {
            let l = self.with[w][i];
            self.count[l] += 1;
            let (c, n) = (self.count[l], self.lessons[l].len);
            if c == n { self.release(w, l); full = Some(l) }
            else if c + 1 == n { let v = self.missing(l); self.forbid[v].push(l); new.push(v) }
        }
        full
    }
    fn pop(&mut self, w: usize) {
        for i in 0..self.with[w].len() {
            let l = self.with[w][i];
            let (c, n) = (self.count[l], self.lessons[l].len);
            if c + 1 == n { let v = self.missing(l); self.release(v, l) }
            self.count[l] -= 1;
            if c == n { self.forbid[w].push(l) }
        }
        self.at[w] = usize::MAX;
        self.depth -= 1;
        for &d in &self.p.asks[w] { self.by[d].pop(); }
    }
    fn activate(&mut self, l: usize) {
        let ws = self.lessons[l].words.list();
        self.count[l] = ws.iter().filter(|&&w| self.at[w] != usize::MAX).count();
        for &w in &ws { self.with[w].push(l) }
        if self.count[l] + 1 == ws.len() { let v = self.missing(l); self.forbid[v].push(l) }
    }
    /// Why `v` isn't possible: known words, demands, and perhaps a lesson.
    fn reason(&self, v: usize, need: &mut Bits, touch: &mut Bits) -> Option<usize> {
        if self.gone.contains(&v) { return None }
        if self.at[v] != usize::MAX { need.set(v); return None }
        let mut best = (usize::MAX, 0, None);
        for &d in &self.p.asks[v] {
            if self.by[d].len() < self.quota[d] { continue }
            let mut cost = if self.by[d].len() >= 2 || touch.has(d) { 0 } else { 1 };
            for &w in &self.by[d] { if !need.has(w) { cost += 2 + 2 * self.at[w] } }
            if cost < best.0 { best = (cost, d, None) }
        }
        for &l in &self.forbid[v] {
            let mut cost = 1;
            for w in self.lessons[l].words.list() { if w != v && !need.has(w) { cost += 2 + 2 * self.at[w] } }
            if cost < best.0 { best = (cost, 0, Some(l)) }
        }
        assert!(best.0 < usize::MAX);
        match best.2 {
            None => {
                let d = best.1;
                for &w in &self.by[d] { need.set(w) }
                if self.by[d].len() < self.base(d) + 1 { touch.set(d) }
            }
            Some(l) => {
                let mut ws = self.lessons[l].words;
                ws.clear(v);
                need.join(&ws);
                touch.join(&self.lessons[l].touch);
            }
        }
        best.2
    }
    /// How many words a demand has if `q` doesn't serve it.
    fn base(&self, d: usize) -> usize { 1 + self.p.asks[self.gone[0]].contains(&d) as usize }
    fn demand(&self, d: usize, kids: Vec<(usize, Why)>) -> Why {
        let (mut need, mut touch, mut size, mut table) = (Bits::NONE, Bits::NONE, 1, false);
        touch.set(d);
        for (v, k) in &kids {
            let mut n = k.need;
            n.clear(*v);
            need.join(&n);
            touch.join(&k.touch);
            size += k.size;
            table |= k.table;
        }
        let mut list: Vec<(usize, Rc<Proof>)> = kids.into_iter().map(|(v, k)| (v, k.proof)).collect();
        for &v in &self.p.row[d] {
            if !list.iter().any(|k| k.0 == v) {
                if let Some(l) = self.reason(v, &mut need, &mut touch) { list.push((v, Rc::new(Proof::Lesson(l)))); size += 1; table |= self.lessons[l].table }
            }
        }
        Why { need, touch, proof: Rc::new(Proof::Demand(d, list)), size, table }
    }
    fn wrap(&mut self, log: &[(usize, usize)], mut y: Why) -> Why {
        for &(d, w) in log.iter().rev() {
            self.pop(w);
            if y.need.has(w) { y = self.demand(d, vec![(w, y)]) }
        }
        y
    }
    fn of_lesson(&self, l: usize) -> Why {
        Why { need: self.lessons[l].words, touch: self.lessons[l].touch, proof: Rc::new(Proof::Lesson(l)), size: 1, table: self.lessons[l].table }
    }
    fn learn(&mut self, y: Why) -> Why {
        if y.table && self.small > 0 || y.size < self.small || matches!(*y.proof, Proof::Lesson(_)) { return y }
        let l = self.lessons.len();
        let mut mine = Bits::NONE;
        for &d in &self.p.asks[self.gone[1]] { mine.set(d) }
        let only = if y.touch.meets(&mine) { Some(self.index) } else { None };
        let len = y.need.list().len();
        self.lessons.push(Lesson { words: y.need, len, touch: y.touch, proof: y.proof, only, size: y.size, image: None, table: false });
        self.count.push(0);
        self.activate(l);
        if only.is_none() && y.size >= self.wide {
            let mut seen = vec![y.need];
            for t in 1..self.turns {
                let (mut words, mut touch) = (Bits::NONE, Bits::NONE);
                for w in y.need.list() { words.set(self.p.turns[t].0[w]) }
                if seen.contains(&words) { continue }
                for d in y.touch.list() { touch.set(self.p.turns[t].1[d]) }
                seen.push(words);
                self.lessons.push(Lesson { words, len, touch, proof: Rc::new(Proof::Lesson(l)), only: None, size: y.size, image: Some((l, t)), table: false });
                self.count.push(0);
                if !touch.meets(&mine) { self.activate(l + seen.len() - 1) }
            }
        }
        Why { need: y.need, touch: y.touch, proof: Rc::new(Proof::Lesson(l)), size: 1, table: y.table }
    }
    /// Why a demand can't be met that has too few possible words. If both lists serve it, two can be left.
    fn starve(&mut self, d: usize, s: &State) -> Why {
        let mut kids = vec![];
        for i in 0..self.p.row[d].len() {
            let v = self.p.row[d][i];
            if !s.free[v] { continue }
            let (mut t, mut new) = (s.clone(), vec![]);
            let full = self.push(v, &mut new);
            t.put(self.p, v, &mut vec![]);
            let y = match full { Some(l) => self.of_lesson(l), None => self.starve(d, &t) };
            self.pop(v);
            if !y.need.has(v) { return y }
            kids.push((v, y));
        }
        self.demand(d, kids)
    }
    fn solve(&mut self, mut s: State, mut todo: Vec<usize>) -> Why {
        self.nodes += 1;
        let mut log: Vec<(usize, usize)> = vec![];
        loop {
            let from = log.len();
            let bad = s.force(self.p, &mut todo, &mut log);
            let mut new = vec![];
            for i in from..log.len() {
                if let Some(l) = self.push(log[i].1, &mut new) {
                    let y = self.of_lesson(l);
                    log.truncate(i + 1);
                    let y = self.wrap(&log, y);
                    return self.learn(y);
                }
            }
            if let Some(d) = bad {
                let y = self.starve(d, &s);
                let y = self.wrap(&log, y);
                return self.learn(y);
            }
            for v in 0..N { if s.free[v] && !self.forbid[v].is_empty() { s.drop(self.p, v, &mut todo) } }
            if todo.is_empty() { break }
        }
        let mut all: Vec<(i32, usize)> = (1..N).filter(|&d| s.need[d] > 0)
            .map(|d| ((s.can[d] - s.need[d]) as i32 + if s.need[d] > 1 { 2 } else { 0 }, d)).collect();
        if all.is_empty() {
            let mut words = Bits::NONE;
            for w in 0..N { if self.at[w] != usize::MAX { words.set(w) } }
            let l = self.lessons.len();
            self.lessons.push(Lesson { words, len: words.list().len(), touch: Bits::NONE, proof: Rc::new(Proof::Lesson(l)), only: Some(self.index), size: 1,
                image: None, table: true });
            self.count.push(0);
            self.activate(l);
            self.tables.push(l);
            let y = self.of_lesson(l);
            return self.wrap(&log, y);
        }
        all.sort();
        let value = |fails: bool, g: usize, scale: f64| if fails { 0.002 * (g + 1) as f64 } else { (-(g as f64) / scale).exp2() };
        let mut some: Vec<(f64, usize)> = vec![];
        for (i, &(c, d)) in all.iter().enumerate() {
            if i >= self.width || c > 1 && i > self.width / 4 { break }
            let mut sum = 0.0;
            for &v in &self.p.row[d] {
                if !s.free[v] { continue }
                let (mut t, mut z, mut g) = (s.clone(), vec![], vec![]);
                t.put(self.p, v, &mut z);
                let fails = t.force(self.p, &mut z, &mut g).is_some();
                sum += value(fails, g.len(), self.scale);
            }
            some.push((sum, d));
        }
        some.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let (mut top, mut best) = (f64::MAX, some[0].1);
        for &(_, d) in some.iter().take(self.look) {
            let mut sum = 0.0;
            for i in 0..self.p.row[d].len() {
                let v = self.p.row[d][i];
                if !s.free[v] { continue }
                let (fails, g) = self.probe(&s, v);
                sum += value(fails, g, self.scale);
                if sum >= top { break }
            }
            if sum < top { top = sum; best = d }
        }
        let mut order: Vec<(i64, usize)> = vec![];
        for i in 0..self.p.row[best].len() {
            let v = self.p.row[best][i];
            if !s.free[v] { continue }
            let (fails, g) = self.probe(&s, v);
            order.push((if fails { g as i64 - 1000 } else { -(g as i64) }, v));
        }
        order.sort();
        let mut kids = vec![];
        for (_, v) in order {
            let y = if let Some(&l) = self.forbid[v].first() { self.of_lesson(l) } else {
                let (mut t, mut z) = (s.clone(), vec![]);
                t.put(self.p, v, &mut z);
                let mut new = vec![];
                let full = self.push(v, &mut new);
                assert!(full.is_none());
                for w in new { if t.free[w] { t.drop(self.p, w, &mut z) } }
                let y = self.solve(t, z);
                self.pop(v);
                y
            };
            if !y.need.has(v) { let y = self.wrap(&log, y); return self.learn(y) }
            kids.push((v, y));
        }
        let y = self.demand(best, kids);
        let y = self.wrap(&log, y);
        self.learn(y)
    }
    /// What happens if `v` is added, with the lessons: whether it fails, and how many words are forced.
    fn probe(&mut self, s: &State, v: usize) -> (bool, usize) {
        let (mut t, mut z, mut log) = (s.clone(), vec![], vec![(0, v)]);
        t.put(self.p, v, &mut z);
        let (mut from, mut fails) = (0, false);
        loop {
            fails |= t.force(self.p, &mut z, &mut log).is_some();
            let mut new = vec![];
            while from < log.len() {
                let w = log[from].1;
                from += 1;
                if self.push(w, &mut new).is_some() { fails = true; break }
            }
            if fails { break }
            for w in new { if t.free[w] { t.drop(self.p, w, &mut z) } }
            if z.is_empty() { break }
        }
        for i in (0..from).rev() { self.pop(log[i].1) }
        (fails, log.len())
    }
    /// Refutes a list: a lesson with the empty word only.
    fn refute(&mut self, q: usize) -> usize {
        self.gone[1] = q;
        self.quota = vec![1; N];
        for g in self.gone { for &d in &self.p.asks[g] { self.quota[d] += 1 } }
        self.with = vec![vec![]; N];
        self.forbid = vec![vec![]; N];
        self.count = vec![0; self.lessons.len()];
        let mut mine = Bits::NONE;
        for &d in &self.p.asks[q] { mine.set(d) }
        for l in 0..self.lessons.len() {
            if self.lessons[l].only.is_none() && !self.lessons[l].touch.meets(&mine) { self.activate(l) }
        }
        let mut s = State { need: [0; N], can: [0; N], free: [true; N] };
        for d in 1..N { s.need[d] = self.quota[d] as i8; s.can[d] = self.p.row[d].len() as i8 }
        let mut todo = vec![];
        for g in self.gone { if s.free[g] { s.drop(self.p, g, &mut todo) } }
        s.put(self.p, 0, &mut todo);
        let mut new = vec![];
        self.push(0, &mut new);
        let y = self.solve(s, todo);
        self.pop(0);
        let small = std::mem::replace(&mut self.small, 0);
        let y = self.learn(y);
        self.small = small;
        match *y.proof { Proof::Lesson(l) => l, _ => unreachable!() }
    }
}

/// Writes the lessons that are needed, each with the lists that it is for.
struct Writer<'a> {
    p: &'a Problem, lessons: &'a [Lesson], uses: Vec<usize>, for_: Vec<Bits>, place: Vec<Option<usize>>, long: Vec<bool>,
    out: Vec<(Vec<usize>, Vec<usize>, Vec<usize>)>, cut: usize, first: usize, tables: Vec<usize>,
}
/// What the kernel sees in a state: the words, and how many of them each demand has, of how many.
struct Seen { known: Vec<bool>, load: Vec<usize>, room: Vec<usize>, shut: Vec<usize> }
impl<'a> Writer<'a> {
    fn original(&self, l: usize, t: usize) -> (usize, usize) {
        match self.lessons[l].image { None => (l, t), Some((m, u)) => (m, self.p.product[t][u]) }
    }
    fn parts(&self, l: usize) -> Vec<(usize, usize)> {
        let (mut todo, mut found) = (vec![self.lessons[l].proof.clone()], vec![]);
        while let Some(t) = todo.pop() {
            match &*t { Proof::Lesson(m) => if !self.lessons[*m].table || matches!(*self.lessons[*m].proof, Proof::Demand(..)) { found.push(self.original(*m, 0)) }, Proof::Demand(_, kids) => todo.extend(kids.iter().map(|k| k.1.clone())) }
        }
        found
    }
    fn kept(&self, l: usize) -> bool { self.place[l].is_some() || self.long[l] || self.uses[l] > 1 && self.lessons[l].size >= self.cut }
    /// A lesson that is used once gets its own certificate too if the one that uses it would grow too long.
    fn divide(&mut self) {
        let mut full = vec![0; self.lessons.len()];
        for l in 0..full.len() {
            if self.uses[l] == 0 { continue }
            let (mut todo, mut n) = (vec![self.lessons[l].proof.clone()], 0);
            while let Some(t) = todo.pop() {
                match &*t {
                    Proof::Lesson(m) if self.tables.contains(m) => n += 1,
                    Proof::Lesson(m) => { let m = self.original(*m, 0).0; n += if self.kept(m) { 1 } else { full[m] } }
                    Proof::Demand(_, kids) => { n += 1; todo.extend(kids.iter().map(|k| k.1.clone())) }
                }
            }
            full[l] = n;
            self.long[l] = n > 3000;
        }
    }
    fn write(&self, proof: &Rc<Proof>, t: usize, s: &mut Seen, out: &mut Vec<usize>) {
        let (word, ask) = &self.p.turns[t];
        match &**proof {
            Proof::Lesson(l) => {
                if let Some(i) = self.tables.iter().position(|m| m == l) { out.push(2 * (2047 * 2048 + i) + 1); return }
                let (l, t) = self.original(*l, t);
                if self.kept(l) { out.push(2 * (self.place[l].expect("order") * 12 + t) + 1) } else { self.write(&self.lessons[l].proof, t, s, out) }
            }
            Proof::Demand(d, kids) => {
                if let Some(k) = kids.iter().find(|k| s.known[word[k.0]]) { return self.write(&k.1, t, s, out) }
                let d = ask[*d];
                assert!(s.load[d] < s.room[d]);
                out.push(2 * d);
                for &v in &self.p.row[d] {
                    if s.known[v] || s.shut.contains(&v) || self.p.asks[v].iter().any(|&e| s.load[e] >= s.room[e]) { continue }
                    let k = kids.iter().find(|k| word[k.0] == v).expect("a reason");
                    s.known[v] = true;
                    for &e in &self.p.asks[v] { s.load[e] += 1 }
                    self.write(&k.1, t, s, out);
                    s.known[v] = false;
                    for &e in &self.p.asks[v] { s.load[e] -= 1 }
                }
            }
        }
    }
    fn lesson(&mut self, l: usize) {
        let lists = self.for_[l].list();
        let mut room = vec![1; N];
        for &d in &self.p.asks[self.first] { room[d] += 1 }
        let mut extra = Bits::NONE;
        for &q in &lists { for &d in &self.p.asks[q] { extra.set(d) } }
        for d in extra.list() { room[d] += 1 }
        let shut = if lists.len() == 1 { vec![self.first, lists[0]] } else { vec![self.first] };
        let mut s = Seen { known: vec![false; N], load: vec![0; N], room, shut };
        let words = self.lessons[l].words.list();
        for &w in words.iter().chain(&[0]) { if !s.known[w] { s.known[w] = true; for &e in &self.p.asks[w] { s.load[e] += 1 } } }
        let mut out = vec![];
        self.write(&self.lessons[l].proof, 0, &mut s, &mut out);
        self.place[l] = Some(self.out.len());
        self.out.push((words.into_iter().filter(|&w| w != 0).collect(), lists, out));
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let p = Problem::new();
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let qs: Vec<usize> = text.split_whitespace().map(|l| p.number[&l.bytes().map(|b| b - b'0').collect::<Word>()]).collect();
    let first = p.number[&vec![0, 1, 2]];
    let mut s = Search { p: &p, gone: [first, 0], quota: vec![], by: vec![vec![]; N], at: vec![usize::MAX; N], depth: 0, lessons: vec![], with: vec![],
        count: vec![], forbid: vec![], width: args[1].parse().unwrap(), scale: args[2].parse().unwrap(), small: args[3].parse().unwrap(), nodes: 0, index: 0, turns: args[5].parse().unwrap(), wide: args[6].parse().unwrap(),
        look: args[7].parse().unwrap(), tables: vec![] };
    let start = std::time::Instant::now();
    let mut roots = vec![];
    // the second time, all lists have the lessons of all others
    for pass in 0..args[8].parse().unwrap() {
        roots.clear();
        for (i, &q) in qs.iter().enumerate() {
            s.index = i + pass * qs.len();
            let (n, l) = (s.nodes, s.lessons.len());
            roots.push(s.refute(q));
            let steps: usize = s.lessons[l..].iter().map(|x| if x.only.is_some() { x.size } else { 0 }).sum();
            eprintln!("{:?}: {} nodes, {} lessons, {} steps for it, {:.0} s", p.words[q], s.nodes - n, s.lessons.len() - l, steps, start.elapsed().as_secs_f64());
        }
    }
    let n = s.lessons.len();
    let mut w = Writer { p: &p, lessons: &s.lessons, uses: vec![0; n], for_: vec![Bits::NONE; n], place: vec![None; n], long: vec![false; n], out: vec![],
        cut: args[4].parse().unwrap(), first, tables: s.tables.clone() };
    for (&q, &r) in qs.iter().zip(&roots) { w.uses[r] = 2; w.for_[r].set(q) }
    // later lessons use earlier ones only
    for l in (0..n).rev() {
        if w.uses[l] == 0 { continue }
        for (m, t) in w.parts(l) {
            w.uses[m] += 1;
            for q in w.for_[l].list() { let q = p.turns[p.inverse[t]].0[q]; w.for_[m].set(q) }
        }
    }
    w.divide();
    let used: Vec<usize> = (0..n).filter(|&l| w.uses[l] > 0 && (w.kept(l) || roots.contains(&l))).collect();
    for l in used { w.lesson(l) }
    let steps: usize = w.out.iter().map(|x| x.2.len()).sum();
    let words: usize = w.out.iter().map(|x| x.0.len()).sum();
    eprintln!("{} lessons, {} steps, {} words", w.out.len(), steps, words);
    let join = |l: &[usize]| l.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
    for &l in &s.tables { println!("table|{}", join(&s.lessons[l].words.list())) }
    for (ws, f, cs) in &w.out { println!("{}|{}|{}", join(ws), join(f), join(cs)) }
}
