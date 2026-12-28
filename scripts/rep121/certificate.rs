// Step REP121: find the certificates in Cleap/Tests/REP121{One,Two,Three}.lean. Nothing relies on this program: a wrong
// certificate makes the check in Lean fail. It can't make it accept a table that is possible.
//
//     rustc -O -o /tmp/certificate121 scripts/rep121/certificate.rs
//     /tmp/certificate121 1          # the certificates of the first module; also: 2, 3. Ten seconds each on four cores
//
// The letters are 0 to 5, by their places in the order of the pairs, and one word of four letters is absent. A demand is a
// letter m and a word u without it. A table has one word for each demand, that is, a word that is u once m is taken out, and
// two for each demand of the absent word. Each start says which words the demands of the absent word have. The search from a
// start is that of steps REP95 and REP110: it takes a demand with one possible word at once. Otherwise it tries some open
// demands and keeps the one after whose words the most is settled. When a branch fails, the steps that the failure doesn't
// need are left out. Of a few settings the shortest certificate is kept.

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

fn without(m: u8, w: &[u8]) -> Word {
    w.iter().copied().filter(|&x| x != m).collect()
}

/// How many of the words are `u` without `m`.
fn among(m: u8, u: &[u8], words: &[Word]) -> usize {
    words.iter().filter(|w| without(m, w) == u).count()
}

/// The words with `p`, if no demand then has too many.
fn put(gone: &Word, mut words: Vec<Word>, p: &Word) -> Option<Vec<Word>> {
    if words.contains(p) {
        return Some(words);
    }
    let fits = (0..6).all(|m| {
        let u = without(m, p);
        among(m, &u, &words) <= usize::from(without(m, gone) == u)
    });
    words.insert(0, p.clone());
    fits.then_some(words)
}

/// The starts, in the order of `Single.starts` in Cleap/Bridge/REP121Order.lean.
fn starts(gone: &Word) -> Vec<Vec<Word>> {
    let mut sure: Vec<Word> = vec![vec![]];
    for a in 0..6 {
        for b in a + 1..6 {
            sure.push(vec![a, b]);
            sure.extend((b + 1..6).map(|c| vec![c, b, a]));
        }
    }
    let mut all = vec![sure];
    for m in gone.iter().copied().chain((0..6).filter(|m| !gone.contains(m))) {
        let u = without(m, gone);
        let mut servers = vec![u.clone()];
        servers.extend((0..=u.len()).map(|i| [&u[..i], &[m], &u[i..]].concat()));
        servers.retain(|w| w != gone);
        let mut next = vec![];
        for words in all {
            for (i, a) in servers.iter().enumerate() {
                for b in &servers[i + 1..] {
                    next.extend(put(gone, words.clone(), a).and_then(|words| put(gone, words, b)));
                }
            }
        }
        all = next;
    }
    all
}

/// The words of four letters, one of each and its mirror image, without the three that some table lacks.
fn lists(p: &Problem) -> Vec<Word> {
    let back = |w: &Word| -> Word { w.iter().rev().map(|x| 5 - x).collect() };
    let possible = |w: &Word| w.windows(2).all(|x| x[0] == x[1] + 1);
    p.words.iter().filter(|w| w.len() == 4 && **w <= back(w) && !possible(w)).cloned().collect()
}

fn certificates(p: &Problem, work: &[Vec<Word>]) -> Vec<Vec<usize>> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done = std::sync::Mutex::new(vec![vec![]; work.len()]);
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get()) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if i >= work.len() {
                    return;
                }
                let words: Vec<usize> = work[i].iter().map(|w| p.index[w]).collect();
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
    done.into_inner().unwrap()
}

/// A theorem has about so many steps, and a module so many theorems.
const STEPS: usize = 2600;
const THEOREMS: usize = 10;

fn main() {
    let module: usize = std::env::args().nth(1).and_then(|a| a.parse().ok()).expect("the number of the module");
    let p = problem(6);
    let lists = lists(&p);
    let starts: Vec<Vec<Vec<Word>>> = lists.iter().map(starts).collect();
    let mut certs = certificates(&p, &starts.concat()).into_iter();
    // for each word its certificates with a 0 after each, and a second 0 at the end
    let mut parts: Vec<(Vec<&Word>, Vec<usize>)> = vec![(vec![], vec![])];
    for (w, s) in lists.iter().zip(&starts) {
        let code: Vec<usize> =
            certs.by_ref().take(s.len()).flat_map(|c| c.into_iter().chain([0])).collect::<Vec<_>>().into_iter().chain([0]).collect();
        if !parts.last().unwrap().1.is_empty() && parts.last().unwrap().1.len() + code.len() > STEPS {
            parts.push((vec![], vec![]));
        }
        let part = parts.last_mut().unwrap();
        part.0.push(w);
        part.1.extend(code);
    }
    eprintln!("{} words, {} starts, {} numbers, {} theorems", lists.len(), starts.iter().map(Vec::len).sum::<usize>(),
        parts.iter().map(|p| p.1.len()).sum::<usize>(), parts.len());
    for (i, (words, code)) in parts.iter().enumerate().skip((module - 1) * THEOREMS).take(THEOREMS) {
        let line = |row: &[usize]| format!("  0x1{}", row.iter().map(|n| format!("{n:03x}")).collect::<String>());
        let words: Vec<String> = words.iter().map(|w| format!("{w:?}")).collect();
        let words: Vec<String> = words.chunks(8).map(|c| c.join(", ")).collect();
        println!("def lists{i} : List (List Nat) := [\n  {}]\n", words.join(",\n  "));
        println!("def certs{i} : List Nat := read 12 [\n{}]\n", code.chunks(36).map(line).collect::<Vec<_>>().join(",\n"));
        println!("theorem closed{i} : refuted S₆ (S₆.masks 11) (S₆.rows 11) lists{i} (split (cut certs{i} [])) = true := by decide +kernel\n");
    }
}
