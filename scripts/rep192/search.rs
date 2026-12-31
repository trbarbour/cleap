//! Step REP192: certificates that no table for six fields lacks just two given lists, as Cleap/Bridge/REP192Full.lean checks them.
//!
//!     rustc --edition 2021 -O -C target-cpu=native -o /tmp/search192 scripts/rep192/search.rs
//!     echo "012 0345" | /tmp/search192          # one line for each pair: the pair, a colon and the certificate
//!     /tmp/search192 < scripts/rep192/pairs.txt | python3 scripts/rep192/write.py
//!
//! A demand is a letter `m` and a word `u` without it: the table has one word that is `u` without `m`, and one more for each of the two
//! lists that is. The search takes a demand that has room, tries each word that it can get, and goes on until some demand has too few words
//! left. If a demand has only one word left, it gets it at once. Two things make the tree small:
//!
//! * At each branch the search looks one word ahead at all demands that have room. It takes the one whose words force the most others.
//! * When a branch is refuted, only some of the known words were needed. A step whose word wasn't needed is left out.
//!
//! The certificate has the demands in the order of the kernel's search. Nothing relies on this program. It also says so if it finds a table.
use std::collections::{BTreeSet, HashMap};
use std::io::Read;

const LETTERS: u8 = 6;
/// Demands with more than one spare word are looked at only if they are among so many.
const LOOK: usize = 1000;
/// So many forced words halve the work that a branch is thought to need.
const HALF: f64 = 70.0;

type Word = Vec<u8>;

fn all_words(w: &mut Word, out: &mut Vec<Word>) {
    out.push(w.clone());
    for x in 0..LETTERS {
        if !w.contains(&x) { w.push(x); all_words(w, out); w.pop(); }
    }
}

/// The words, the demands, and which serve which.
struct Setup {
    number: HashMap<Word, usize>,
    /// The demands of each word.
    asks: Vec<Vec<usize>>,
    /// The words for each demand, by their numbers.
    words: Vec<Vec<usize>>,
    /// The same in the order in which the kernel tries them, and the number that the certificate gives the demand.
    order: Vec<Vec<usize>>,
    name: Vec<usize>,
}

fn setup() -> Setup {
    let mut all = vec![];
    all_words(&mut vec![], &mut all);
    let number: HashMap<Word, usize> = all.iter().cloned().zip(0..).collect();
    let (mut ids, mut asks, mut words, mut order, mut name) = (HashMap::new(), vec![], Vec::<Vec<usize>>::new(), vec![], vec![]);
    for (i, w) in all.iter().enumerate() {
        asks.push((0..LETTERS).map(|m| {
            let u: Word = w.iter().copied().filter(|x| *x != m).collect();
            let d = *ids.entry((m, u.clone())).or_insert_with(|| {
                let with = |j: usize| { let mut v = u.clone(); v.insert(j, m); number[&v] };
                name.push(with(0));
                order.push(std::iter::once(number[&u]).chain((0..=u.len()).map(with)).collect());
                words.push(vec![]);
                words.len() - 1
            });
            words[d].push(i);
            d
        }).collect());
    }
    Setup { number, asks, words, order, name }
}

/// For each demand its room and how many words it can still get, and for each word whether it can still be new.
#[derive(Clone)]
struct State { room: Vec<i8>, left: Vec<i8>, free: Vec<bool> }

/// A refuted state: a demand, what each of its words leads to, the known words that this needs, and the number of steps.
struct Node { demand: usize, next: Vec<(usize, Node)>, need: BTreeSet<usize>, size: usize }

struct Search<'a> {
    z: &'a Setup,
    gone: [usize; 2],
    room: Vec<i8>,
    /// The known words of each demand, and when each word got known.
    known: Vec<Vec<usize>>,
    since: Vec<Option<usize>>,
    depth: usize,
}

impl Search<'_> {
    /// The word can't be new any more. Demands that have no spare word left go to `todo`.
    fn drop(&self, s: &mut State, w: usize, todo: &mut Vec<usize>) {
        s.free[w] = false;
        for &d in &self.z.asks[w] {
            s.left[d] -= 1;
            if s.room[d] > 0 && s.left[d] <= s.room[d] { todo.push(d); }
        }
    }

    /// The table gets the word.
    fn put(&self, s: &mut State, w: usize, todo: &mut Vec<usize>) {
        self.drop(s, w, todo);
        for &d in &self.z.asks[w] {
            s.room[d] -= 1;
            if s.room[d] == 0 {
                for &v in &self.z.words[d] { if s.free[v] { self.drop(s, v, todo); } }
            }
        }
    }

    /// Puts in all words that are forced. Returns them, with their demands, and a demand that has too few words left.
    fn forced(&self, s: &mut State, todo: &mut Vec<usize>) -> (Vec<(usize, usize)>, Option<usize>) {
        let mut steps = vec![];
        let short = |s: &State, l: &[usize]| l.iter().copied().find(|&d| s.room[d] > 0 && s.left[d] < s.room[d]);
        if let Some(d) = short(s, todo) { return (steps, Some(d)); }
        let mut i = 0;
        while i < todo.len() {
            let d = todo[i];
            i += 1;
            if s.room[d] == 1 && s.left[d] == 1 {
                let w = self.free(s, d)[0];
                steps.push((d, w));
                let old = todo.len();
                self.put(s, w, todo);
                if let Some(d) = short(s, &todo[old..]) { return (steps, Some(d)); }
            }
        }
        (steps, None)
    }

    fn free(&self, s: &State, d: usize) -> Vec<usize> { self.z.words[d].iter().copied().filter(|&v| s.free[v]).collect() }

    /// The state with one word more, how many words this forces, and whether it is refuted.
    fn ahead(&self, s: &State, v: usize) -> (usize, bool) {
        let (mut t, mut todo) = (s.clone(), vec![]);
        self.put(&mut t, v, &mut todo);
        let (steps, short) = self.forced(&mut t, &mut todo);
        (steps.len(), short.is_some())
    }

    fn know(&mut self, w: usize) {
        self.since[w] = Some(self.depth);
        self.depth += 1;
        for &d in &self.z.asks[w] { self.known[d].push(w); }
    }

    fn forget(&mut self, w: usize) {
        self.since[w] = None;
        self.depth -= 1;
        for &d in &self.z.asks[w] { self.known[d].pop(); }
    }

    /// Adds known words that keep `v` from being new: those of one full demand, the oldest and fewest.
    fn why(&self, v: usize, need: &mut BTreeSet<usize>) {
        if self.gone.contains(&v) { return; }
        if self.since[v].is_some() { need.insert(v); return; }
        let full = self.z.asks[v].iter().filter(|&&d| self.known[d].len() >= self.room[d] as usize);
        let cost = |d: usize| self.known[d].iter().filter(|w| !need.contains(w)).map(|&w| 1 + self.since[w].unwrap()).sum::<usize>();
        let d = *full.min_by_key(|&&d| cost(d)).expect("a word that can't be new has a full demand");
        need.extend(&self.known[d]);
    }

    /// Takes back the steps, and leaves out those that `sub` doesn't need.
    fn wrap(&mut self, steps: &[(usize, usize)], mut sub: Node) -> Node {
        for &(d, w) in steps.iter().rev() {
            self.forget(w);
            if !sub.need.remove(&w) { continue; }
            let mut need = sub.need.clone();
            for &v in &self.z.words[d] { if v != w { self.why(v, &mut need); } }
            sub = Node { demand: d, need, size: sub.size + 1, next: vec![(w, sub)] };
        }
        sub
    }

    /// The demand to branch at, or none if no demand has room.
    fn choose(&self, s: &State) -> Option<usize> {
        let mut open: Vec<(i8, usize)> = (0..s.room.len()).filter(|&d| s.room[d] > 0)
            .map(|d| (s.left[d] - s.room[d] + if s.room[d] > 1 { 2 } else { 0 }, d)).collect();
        open.sort();
        let mut best: Option<(f64, usize)> = None;
        for (i, &(spare, d)) in open.iter().enumerate() {
            if spare > 1 && best.is_some() && i >= LOOK { break; }
            let tried: Vec<_> = self.free(s, d).into_iter().map(|v| self.ahead(s, v)).collect();
            if tried.iter().all(|t| t.1) { return Some(d); }
            let work: f64 = tried.iter().map(|&(n, short)| if short { 0.002 * (n + 1) as f64 } else { (-(n as f64) / HALF).exp2() }).sum();
            if best.map_or(true, |b| 1.0 / work > b.0) { best = Some((1.0 / work, d)); }
        }
        best.map(|b| b.1)
    }

    /// Refutes the state, or returns none if it has found a table.
    fn solve(&mut self, mut s: State, mut todo: Vec<usize>) -> Option<Node> {
        let (mut steps, short) = self.forced(&mut s, &mut todo);
        for &(_, w) in &steps { self.know(w); }
        if let Some(d) = short {
            while let Some(&w) = self.free(&s, d).last() {
                steps.push((d, w));
                self.know(w);
                self.put(&mut s, w, &mut todo);
            }
            let mut need = BTreeSet::new();
            for &v in &self.z.words[d] { self.why(v, &mut need); }
            return Some(self.wrap(&steps, Node { demand: d, next: vec![], need, size: 1 }));
        }
        let d = self.choose(&s)?;
        // The hardest word comes last: a refutation that doesn't need its word serves the whole state.
        let mut words: Vec<(i64, usize)> = self.free(&s, d).into_iter().map(|v| {
            let (n, short) = self.ahead(&s, v);
            (if short { n as i64 - 1000 } else { -(n as i64) }, v)
        }).collect();
        words.sort();
        let mut node = Node { demand: d, next: vec![], need: BTreeSet::new(), size: 1 };
        for (_, v) in words {
            let (mut t, mut todo) = (s.clone(), vec![]);
            self.put(&mut t, v, &mut todo);
            self.know(v);
            let sub = self.solve(t, todo)?;
            self.forget(v);
            if !sub.need.contains(&v) { return Some(self.wrap(&steps, sub)); }
            node.size += sub.size;
            node.need.extend(sub.need.iter().filter(|w| **w != v));
            node.next.push((v, sub));
        }
        for &v in &self.z.words[d] { if !s.free[v] { self.why(v, &mut node.need); } }
        Some(self.wrap(&steps, node))
    }

    fn emit(&self, n: &Node, out: &mut Vec<String>) {
        out.push(self.z.name[n.demand].to_string());
        for v in &self.z.order[n.demand] {
            for (w, sub) in &n.next { if w == v { self.emit(sub, out); } }
        }
    }
}

fn certificate(z: &Setup, p: usize, q: usize) -> Option<Vec<String>> {
    let mut room = vec![1; z.words.len()];
    for g in [p, q] { for &d in &z.asks[g] { room[d] += 1; } }
    let mut s = State { left: z.words.iter().map(|l| l.len() as i8).collect(), free: vec![true; z.asks.len()], room: room.clone() };
    for g in [p, q] { s.free[g] = false; for &d in &z.asks[g] { s.left[d] -= 1; } }
    let mut todo: Vec<usize> = (0..room.len()).filter(|&d| s.left[d] <= s.room[d]).collect();
    let mut search = Search { z, gone: [p, q], known: vec![vec![]; room.len()], room, since: vec![None; z.asks.len()], depth: 0 };
    search.put(&mut s, 0, &mut todo);
    search.know(0);
    let node = search.solve(s, todo)?;
    let mut out = vec![];
    search.emit(&node, &mut out);
    assert_eq!(out.len(), node.size);
    Some(out)
}

fn main() {
    let z = setup();
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    std::thread::scope(|scope| {
        let runs: Vec<_> = text.lines().map(|line| {
            let z = &z;
            (line, scope.spawn(move || {
                let g: Vec<usize> = line.split(' ').map(|w| z.number[&w.bytes().map(|b| b - b'0').collect::<Word>()]).collect();
                certificate(z, g[0], g[1])
            }))
        }).collect();
        for (line, run) in runs {
            match run.join().unwrap() {
                Some(c) => println!("{line}: {}", c.join(" ")),
                None => println!("{line}: there is a table"),
            }
        }
    });
}
