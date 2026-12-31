//! Step REP185A: all bijective tables without the empty word that have some words, as certificates for `Reuse.tables` (step REP72).
//! Usage: tables WIDTH < lines. Input line: `letters | numbers of the known words`. Output line: `certificate | words of a table | ...`.
//! Words have the numbers of step REP72's `code`: alphabetic order, each word before those that begin with it.
use std::io::Read;
type Word = Vec<u8>;
struct Problem { row: Vec<Vec<usize>>, asks: Vec<Vec<usize>> }
/// `n`: the free words of each demand. `dead`: how often a word is blocked. `done`: whether a demand is served.
#[derive(Clone)]
struct State { n: Vec<u8>, dead: Vec<bool>, done: Vec<bool>, have: Vec<usize>, todo: Vec<usize> }
impl Problem {
    fn new(k: u8) -> Problem {
        fn grow(k: u8, w: &mut Word, out: &mut Vec<Word>) { out.push(w.clone()); for x in 0..k { if !w.contains(&x) { w.push(x); grow(k, w, out); w.pop(); } } }
        let mut words = vec![]; grow(k, &mut vec![], &mut words);
        let number: std::collections::HashMap<Word, usize> = words.iter().cloned().zip(0..).collect();
        let mut p = Problem { row: vec![vec![]; words.len()], asks: vec![vec![]; words.len()] };
        for d in 1..words.len() {
            let (m, u) = (words[d][0], &words[d][1..]); p.row[d].push(number[u]);
            for i in 0..=u.len() { let mut v = u.to_vec(); v.insert(i, m); p.row[d].push(number[&v]); }
            for j in 0..p.row[d].len() { let v = p.row[d][j]; p.asks[v].push(d); }
        }
        p
    }
    fn block(&self, s: &mut State, v: usize) { if !s.dead[v] { s.dead[v] = true; for &d in &self.asks[v] { s.n[d] -= 1; if s.n[d] < 2 && !s.done[d] { s.todo.push(d) } } } }
    fn add(&self, s: &mut State, v: usize) { s.have.push(v); for &d in &self.asks[v] { s.done[d] = true; } for &d in &self.asks[v] { for &w in &self.row[d] { self.block(s, w) } } }
    /// Takes all words that are the last ones for a demand. False: some demand has none.
    fn settle(&self, s: &mut State, cert: &mut Vec<usize>) -> bool {
        loop {
            if let Some(&d) = s.todo.iter().find(|&&d| !s.done[d] && s.n[d] == 0) { cert.push(d); return false }
            let Some(d) = s.todo.pop() else { return true };
            if s.done[d] || s.n[d] != 1 { continue }
            let v = *self.row[d].iter().find(|&&v| !s.dead[v]).unwrap(); cert.push(d); self.add(s, v);
        }
    }
    fn go(&self, mut s: State, width: usize, cert: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if !self.settle(&mut s, cert) { return }
        let mut open: Vec<usize> = (1..self.row.len()).filter(|&d| !s.done[d]).collect();
        if open.is_empty() { cert.push(1); out.push(s.have); return }
        open.sort_by_key(|&d| s.n[d]); open.truncate(width);
        let mut best = (f64::MAX, 0);
        for &d in &open {
            let mut x = 0.0;
            for &v in &self.row[d] { if !s.dead[v] { let mut t = s.clone(); self.add(&mut t, v); let mut c = vec![]; let l = t.have.len(); if self.settle(&mut t, &mut c) { x += (-((t.have.len() - l) as f64) / 12.0).exp() } else { x += 0.0005 * c.len() as f64 } } }
            if x < best.0 { best = (x, d) }
        }
        let d = best.1; cert.push(d);
        for &v in &self.row[d] { if !s.dead[v] { let mut t = s.clone(); self.add(&mut t, v); self.go(t, width, cert, out) } }
    }
}
fn main() {
    let width = std::env::args().nth(1).map_or(40, |x| x.parse().unwrap());
    let mut text = String::new(); std::io::stdin().read_to_string(&mut text).unwrap();
    for l in text.lines() {
        let (k, ws) = l.split_once('|').unwrap(); let p = Problem::new(k.trim().parse().unwrap()); let c = p.row.len();
        let mut s = State { n: p.row.iter().map(|r| r.len() as u8).collect(), dead: vec![false; c], done: vec![false; c], have: vec![], todo: vec![] };
        s.done[0] = true; p.block(&mut s, 0);
        let (mut cert, mut out) = (vec![], vec![]);
        for v in ws.split_whitespace() { let v: usize = v.parse().unwrap(); assert!(!s.dead[v]); p.add(&mut s, v); }
        p.go(s, width, &mut cert, &mut out);
        let j = |l: &[usize]| l.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
        println!("{} | {}", j(&cert), out.iter().map(|t| j(t)).collect::<Vec<_>>().join(" | "));
    }
}
