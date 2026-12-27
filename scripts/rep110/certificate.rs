// Step REP110: find the certificates in Cleap/Tests/REP110Data.lean. Nothing relies on this program: a wrong certificate
// makes the check in Lean fail. It can't make it accept a table that is possible.
//
//     rustc -O -o /tmp/certificate110 scripts/rep110/certificate.rs
//     /tmp/certificate110            # ten seconds on four cores
//
// The letters are 0 to 5, and the absent words are 0 1 2 and 2 1 0. A demand is a letter m and a word u without it. A table
// has one word for each demand, that is, a word that is u once m is taken out, and one more for each absent word that is u
// without m. Each start says which words the demands of the absent words have. The search from a start is that of step REP95:
// it takes a demand with one possible word at once. Otherwise it tries some open demands and keeps the one after whose words
// the most is settled. When a branch fails, the steps that the failure doesn't need are left out. Of a few settings the
// shortest certificate is kept.

use std::collections::HashMap;

type Word = Vec<u8>;

struct Problem {
    words: Vec<Word>, // in alphabetic order, so the place is the number that Lean gives the word
    index: HashMap<Word, usize>,
    serves: Vec<Vec<usize>>,     // for each demand m u, by the number of the word m u, the words that serve it
    demands_of: Vec<Vec<usize>>, // for each word the demands that it serves
}

fn problem(letters: u8) -> Problem {
    fn extend(letters: u8, w: &mut Word, words: &mut Vec<Word>) {
        words.push(w.clone());
        for c in 0..letters {
            if !w.contains(&c) {
                w.push(c);
                extend(letters, w, words);
                w.pop();
            }
        }
    }
    let mut words = vec![];
    extend(letters, &mut vec![], &mut words);
    let index: HashMap<Word, usize> = words.iter().cloned().enumerate().map(|(i, w)| (w, i)).collect();
    let mut serves = vec![vec![]; words.len()];
    let mut demands_of = vec![vec![]; words.len()];
    for (d, demand) in words.iter().enumerate().skip(1) {
        let (m, u) = (demand[0], &demand[1..]);
        serves[d].push(index[u]);
        for i in 0..=u.len() {
            let mut w = u.to_vec();
            w.insert(i, m);
            serves[d].push(index[&w]);
        }
        serves[d].iter().for_each(|&w: &usize| demands_of[w].push(d));
    }
    Problem { words, index, serves, demands_of }
}

#[derive(Clone)]
struct State {
    open: Vec<bool>,                    // words that can still be taken
    options: Vec<usize>,                // how many of them there are for each demand
    server: Vec<Option<usize>>,         // a word that serves a demand
    time: Vec<usize>,                   // when a word was taken; 0 for the words at the start
    trail: Vec<(Option<usize>, usize)>, // the demand (none for a choice) and its word
}

/// A demand, with a branch for each word that shares no demand with those that are there.
#[derive(Clone)]
struct Tree(usize, Vec<Tree>);

type Reason = (Tree, Vec<bool>); // a refutation, and the words that it needs

impl Problem {
    fn close(&self, s: &mut State, w: usize, queue: &mut Vec<usize>) -> Option<usize> {
        let mut failed = None;
        for &d in &self.demands_of[w] {
            for &v in &self.serves[d] {
                if std::mem::replace(&mut s.open[v], false) {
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

    /// The state with some words, which may share demands of the absent word.
    fn start(&self, words: &[usize]) -> (State, Option<usize>) {
        let mut s = State {
            open: vec![true; self.words.len()],
            options: self.serves.iter().map(Vec::len).collect(),
            server: vec![None; self.serves.len()],
            time: vec![0; self.words.len()],
            trail: vec![],
        };
        s.server[0] = Some(0); // the empty word is no demand
        for &w in words {
            self.demands_of[w].iter().for_each(|&d| s.server[d] = Some(w));
        }
        let mut queue = vec![];
        let failed = words.iter().fold(None, |f, &w| self.close(&mut s, w, &mut queue).or(f));
        let failed = failed.or_else(|| self.settle(&mut s, queue));
        (s, failed)
    }

    /// Take a word. Returns a demand that is left without a word, if there is one.
    fn take(&self, s: &mut State, queue: &mut Vec<usize>, via: Option<usize>, w: usize) -> Option<usize> {
        s.trail.push((via, w));
        s.time[w] = s.trail.len();
        for &d in &self.demands_of[w] {
            assert!(s.server[d].replace(w).is_none());
        }
        self.close(s, w, queue)
    }

    /// Take the words that are the only ones left for a demand.
    fn settle(&self, s: &mut State, mut queue: Vec<usize>) -> Option<usize> {
        let mut i = 0;
        while i < queue.len() {
            let d = queue[i];
            i += 1;
            if s.server[d].is_none() {
                match self.serves[d].iter().copied().find(|&v| s.open[v]) {
                    None => return Some(d),
                    Some(w) => {
                        let failed = self.take(s, &mut queue, Some(d), w);
                        if failed.is_some() {
                            return failed;
                        }
                    }
                }
            }
        }
        None
    }

    /// Mark words taken before `time` that exclude the words for `d`, except those in `kept`. The start needs no mark.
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
    fn wrap(&self, s: &State, from: usize, (mut tree, mut needed): Reason) -> Reason {
        for &(via, w) in s.trail[from..].iter().rev() {
            if std::mem::replace(&mut needed[w], false) {
                let d = via.expect("a forced word");
                self.blame(s, d, s.time[w], &[w], &mut needed);
                tree = Tree(d, vec![tree]);
            }
        }
        (tree, needed)
    }

    /// The refutation of a state in which the demand `d` has no word.
    fn dead(&self, s: &State, from: usize, d: usize) -> Reason {
        let mut needed = vec![false; self.words.len()];
        self.blame(s, d, usize::MAX, &[], &mut needed);
        self.wrap(s, from, (Tree(d, vec![]), needed))
    }

    /// The refutation of a state. `look`: how many open demands are tried. `slope`: how fast the estimate falls with the
    /// words that are settled.
    fn refute(&self, s: &State, from: usize, look: usize, slope: f64) -> Reason {
        let mut open: Vec<usize> = (1..self.serves.len()).filter(|&d| s.server[d].is_none()).collect();
        assert!(!open.is_empty(), "there is a table");
        open.sort_by_key(|&d| s.options[d]);
        let here = s.trail.len();
        let mut best: Option<(f64, usize, Vec<(usize, State, Option<usize>)>)> = None;
        for &d in open.iter().take(look) {
            let mut row = vec![];
            for &w in self.serves[d].iter().filter(|&&w| s.open[w]) {
                let (mut t, mut queue) = (s.clone(), vec![]);
                let failed = self.take(&mut t, &mut queue, None, w).or_else(|| self.settle(&mut t, queue));
                row.push((w, t, failed));
            }
            let new = |t: &State| (t.trail.len() - here) as f64;
            let guess = |(_, t, f): &(usize, State, Option<usize>)| match f {
                None => (-new(t) / slope).exp2() * 1000.0,
                Some(_) => new(t) / 1000.0,
            };
            let score: f64 = row.iter().map(guess).sum();
            if best.as_ref().is_none_or(|b| score < b.0) {
                best = Some((score, d, row));
            }
        }
        let (_, demand, row) = best.unwrap();
        let mut needed = vec![false; self.words.len()];
        let (mut kept, mut trees) = (vec![], vec![]);
        for (w, t, failed) in &row {
            let (tree, mut more) = match failed {
                Some(d) => self.dead(t, here + 1, *d),
                None => self.refute(t, here + 1, look, slope),
            };
            if !std::mem::replace(&mut more[*w], false) {
                return self.wrap(s, from, (tree, more)); // the choice doesn't matter
            }
            needed.iter_mut().zip(more).for_each(|(n, m)| *n |= m);
            kept.push(*w);
            trees.push(tree);
        }
        self.blame(s, demand, usize::MAX, &kept, &mut needed);
        self.wrap(s, from, (Tree(demand, trees), needed))
    }
}

fn write(t: &Tree, out: &mut Vec<usize>) {
    out.push(t.0);
    t.1.iter().for_each(|c| write(c, out));
}

const GONE: [&[u8]; 2] = [&[0, 1, 2], &[2, 1, 0]];

fn without(m: u8, w: &[u8]) -> Word {
    w.iter().copied().filter(|&x| x != m).collect()
}

/// How many of the words are `u` without `m`.
fn among<'a>(m: u8, u: &[u8], words: impl IntoIterator<Item = &'a [u8]>) -> usize {
    words.into_iter().filter(|w| without(m, w) == u).count()
}

/// The words with `p`, if no demand then has too many.
fn put(mut words: Vec<Word>, p: &Word) -> Option<Vec<Word>> {
    if words.contains(p) {
        return Some(words);
    }
    let fits = (0..6).all(|m| {
        let u = without(m, p);
        among(m, &u, words.iter().map(Vec::as_slice)) <= among(m, &u, GONE)
    });
    words.insert(0, p.clone());
    fits.then_some(words)
}

/// The starts, in the order of `starts` in Cleap/Tests/REP110Data.lean.
fn starts() -> Vec<Vec<Word>> {
    let given: [&[u8]; 6] = [&[], &[0, 1], &[2, 0], &[3, 4], &[3, 5], &[4, 5]];
    let mut all = vec![given.map(<[u8]>::to_vec).to_vec()];
    for m in 0..6 {
        for g in GONE {
            let u = without(m, g);
            assert_eq!(among(m, &u, GONE), 1); // so two words serve each demand
            let mut servers = vec![u.clone()];
            servers.extend((0..=u.len()).map(|i| [&u[..i], &[m], &u[i..]].concat()));
            servers.retain(|w| !GONE.contains(&w.as_slice()));
            let mut next = vec![];
            for words in all {
                for (i, a) in servers.iter().enumerate() {
                    for b in &servers[i + 1..] {
                        next.extend(put(words.clone(), a).and_then(|words| put(words, b)));
                    }
                }
            }
            all = next;
        }
    }
    all
}

fn main() {
    let p = problem(6);
    let starts = starts();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done = std::sync::Mutex::new(vec![vec![]; starts.len()]);
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get()) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if i >= starts.len() {
                    return;
                }
                let words: Vec<usize> = starts[i].iter().map(|w| p.index[w]).collect();
                let (s, failed) = p.start(&words);
                let mut best: Vec<usize> = vec![];
                for (look, slope) in [(300, 5.0), (400, 20.0), (300, 7.0)] {
                    let (tree, _) = match failed {
                        Some(d) => p.dead(&s, 0, d),
                        None => p.refute(&s, 0, look, slope),
                    };
                    let mut cert = vec![];
                    write(&tree, &mut cert);
                    if best.is_empty() || cert.len() < best.len() {
                        best = cert;
                    }
                }
                done.lock().unwrap()[i] = best;
            });
        }
    });
    let certs = done.into_inner().unwrap();
    eprintln!("{} starts, {} steps, {:?} steps at most", starts.len(), certs.iter().map(Vec::len).sum::<usize>(),
        certs.iter().map(Vec::len).max());
    // the certificates, with a 0 after each
    let numbers: Vec<usize> = certs.into_iter().flat_map(|c| c.into_iter().chain([0])).collect();
    let line = |row: &[usize]| format!("  0x1{}", row.iter().map(|n| format!("{n:03x}")).collect::<String>());
    println!("{}]", numbers.chunks(36).map(line).collect::<Vec<_>>().join(",\n"));
}
