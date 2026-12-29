//! Certificates for step REP151 (Cleap/Bridge/REP151Open.lean): searches with one open absent list. Nothing trusts this program.
//!
//! Each line of the input has the numbers of some words over six fields. The program refutes that a table has these words and
//! lacks `0, 1, 2` and another list, of the fields 0 to 4. For each line it writes the given words that the refutation uses, a bar,
//! and the demands of the search; or `possible` if it finds no refutation within the limit.
//!
//!     rustc -O -o /tmp/search151 scripts/rep151/search.rs && /tmp/search151 < lines.txt > found.txt

use std::collections::HashMap;
use std::io::Read;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

type Word = Vec<u8>;
type Lists = u128;

struct Problem {
    /// The words that serve a demand; demands have the number of the word `m` followed by `u`.
    row: Vec<Vec<usize>>,
    asks: Vec<Vec<usize>>,
    /// The lists that serve a demand.
    set: Vec<Lists>,
    /// The list that a word is, if it is one.
    own: Vec<Lists>,
    /// The demands that `0, 1, 2` serves.
    gone: Vec<bool>,
    all: Lists,
    /// The number of `0, 1, 2`, which is never in the table.
    short: usize,
}

#[derive(Clone)]
struct State {
    /// How many words a demand has: 0, 1 or 2.
    n: Vec<u8>,
    known: Vec<bool>,
    lists: Lists,
}

impl Problem {
    fn new() -> (Problem, HashMap<Word, usize>) {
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
        let mut words = vec![];
        grow(&mut vec![], &mut words);
        let number: HashMap<Word, usize> = words.iter().cloned().zip(0..).collect();
        let k = words.len();
        let mut p = Problem { row: vec![vec![]; k], asks: vec![vec![]; k], set: vec![0; k], own: vec![0; k], gone: vec![false; k], all: 0, short: number[&vec![0, 1, 2]] };
        let mut c = 0;
        for (i, w) in words.iter().enumerate() {
            if w.len() == 5 && !w.contains(&5) {
                p.own[i] = 1 << c;
                p.all |= 1 << c;
                c += 1;
            }
        }
        for d in 1..k {
            let (m, u) = (words[d][0], &words[d][1..]);
            p.row[d].push(number[u]);
            for i in 0..=u.len() {
                let mut v = u.to_vec();
                v.insert(i, m);
                p.row[d].push(number[&v]);
            }
            for &v in &p.row[d] {
                p.asks[v].push(d);
                p.set[d] |= p.own[v];
                p.gone[d] |= v == p.short;
            }
        }
        (p, number)
    }

    /// The lists that are left if the word is added.
    fn left(&self, s: &State, lists: Lists, v: usize) -> Lists {
        if s.known[v] {
            return 0;
        }
        let mut q = lists & !self.own[v];
        for &d in &self.asks[v] {
            match s.n[d] {
                0 => {}
                1 if self.gone[d] => {}
                1 => q &= self.set[d],
                _ => return 0,
            }
        }
        q
    }

    fn add(&self, s: &State, q: Lists, v: usize) -> State {
        let mut t = s.clone();
        t.lists = q;
        t.known[v] = true;
        for &d in &self.asks[v] {
            t.n[d] += 1;
        }
        t
    }

    /// The states after a step at a demand: the words, and whether the lists that don't serve it are a state too.
    fn cases(&self, s: &State, d: usize) -> Option<(Vec<(usize, Lists)>, Lists)> {
        let (q, rest) = match s.n[d] {
            0 => (s.lists, 0),
            1 if self.gone[d] => (s.lists, 0),
            1 if s.lists & self.set[d] != 0 => (s.lists & self.set[d], s.lists & !self.set[d]),
            _ => return None,
        };
        Some((self.row[d].iter().map(|&v| (v, self.left(s, q, v))).filter(|x| x.1 != 0).collect(), rest))
    }

    fn weight(&self, set: &Setting, cs: &(Vec<(usize, Lists)>, Lists)) -> f64 {
        let f = |q: Lists| set.base + (q.count_ones() as f64).powf(set.power);
        cs.0.iter().map(|x| f(x.1)).sum::<f64>() + if cs.1 != 0 { f(cs.1) * set.rest } else { 0.0 }
    }

    fn solve(&self, set: &Setting, s: State, out: &mut Vec<usize>, limit: usize) -> bool {
        if out.len() > limit {
            return false;
        }
        let mut best: Vec<(f64, usize)> = vec![];
        for d in 1..self.row.len() {
            if let Some(cs) = self.cases(&s, d) {
                if cs.0.is_empty() && cs.1 == 0 {
                    out.push(d);
                    return true;
                }
                best.push((self.weight(set, &cs), d));
            }
        }
        best.sort_by(|a, b| a.partial_cmp(b).unwrap());
        best.truncate(set.width);
        let mut top = (f64::MAX, 0);
        for &(_, d) in &best {
            let (vs, rest) = self.cases(&s, d).unwrap();
            let mut states: Vec<State> = vs.iter().map(|&(v, q)| self.add(&s, q, v)).collect();
            if rest != 0 {
                states.push(State { lists: rest, ..s.clone() });
            }
            let mut sum = 0.0;
            for t in &states {
                let mut low = f64::MAX;
                for e in 1..self.row.len() {
                    if let Some(cs) = self.cases(t, e) {
                        low = low.min(self.weight(set, &cs));
                        if low == 0.0 {
                            break;
                        }
                    }
                }
                sum += set.step + low;
            }
            if sum < top.0 {
                top = (sum, d);
            }
        }
        if top.1 == 0 {
            return false;
        }
        let (vs, rest) = self.cases(&s, top.1).unwrap();
        out.push(top.1);
        for (v, q) in vs {
            if !self.solve(set, self.add(&s, q, v), out, limit) {
                return false;
            }
        }
        rest == 0 || self.solve(set, State { lists: rest, ..s }, out, limit)
    }

    fn start(&self, ws: &[usize]) -> State {
        let k = self.row.len();
        let mut s = State { n: vec![0; k], known: vec![false; k], lists: self.all };
        s.known[self.short] = true;
        for &v in ws {
            let q = self.left(&s, s.lists, v);
            s = self.add(&s, q, v);
        }
        s
    }

    /// Whether the kernel would accept it.
    fn right(&self, s: State, cs: &[usize]) -> bool {
        let mut stack = vec![s];
        for &d in cs {
            let Some(s) = stack.pop() else { return false };
            let Some((vs, rest)) = self.cases(&s, d) else { return false };
            if rest != 0 {
                stack.push(State { lists: rest, ..s.clone() });
            }
            for &(v, q) in vs.iter().rev() {
                stack.push(self.add(&s, q, v));
            }
        }
        stack.is_empty()
    }
}

struct Setting {
    width: usize,
    base: f64,
    power: f64,
    rest: f64,
    step: f64,
}

fn main() {
    let (p, _) = Problem::new();
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let lines: Vec<Vec<usize>> = text.lines().map(|l| l.split_whitespace().map(|x| x.parse().unwrap()).collect()).collect();
    let arg = |i: usize, d: usize| std::env::args().nth(i).map_or(d, |x| x.parse().unwrap());
    let (most, tries) = (arg(1, 3000), arg(2, 16));
    let mut settings = vec![];
    for width in [6, 25] {
        for base in [3.0, 20.0] {
            for power in [0.3, 1.0] {
                for step in [0.0, 10.0] {
                    settings.push(Setting { width, base, power, rest: 1.0, step });
                }
            }
        }
    }
    let next = AtomicUsize::new(0);
    let found = Mutex::new(vec![None; lines.len()]);
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= lines.len() {
                    break;
                }
                let mut best: Option<Vec<usize>> = None;
                for set in settings.iter().take(tries) {
                    let limit = best.as_ref().map_or(most, |b| b.len() - 1);
                    let mut out = vec![];
                    if limit > 0 && p.solve(set, p.start(&lines[i]), &mut out, limit) && out.len() <= limit {
                        best = Some(out);
                    }
                }
                let Some(cs) = best else { continue };
                assert!(p.right(p.start(&lines[i]), &cs));
                // The words that aren't used go, the longest ones first.
                let mut ws = lines[i].clone();
                for v in lines[i].iter().rev() {
                    let less: Vec<usize> = ws.iter().copied().filter(|x| x != v).collect();
                    if p.right(p.start(&less), &cs) {
                        ws = less;
                    }
                }
                found.lock().unwrap()[i] = Some((ws, cs));
            });
        }
    });
    let join = |l: &[usize]| l.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
    for f in found.into_inner().unwrap() {
        match f {
            Some((ws, cs)) => println!("{} | {}", join(&ws), join(&cs)),
            None => println!("possible"),
        }
    }
}
