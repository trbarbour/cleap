//! Certificates that no table for six fields has the words of a signature, if its absent words are known (step REP161). This is the
//! search of step REP160 (scripts/rep160/search.rs) in a faster form, and it can look one step further before it chooses a
//! demand. Nothing trusts this program: the kernel checks what `scripts/rep161/modules.py` makes of its output, and that script says
//! how the program is run. The arguments and the output are those of step REP160.
//!
//! At each state all demands with one possible word are served first. Then the program tries the demands with the fewest words, and
//! goes on where the words force the most others. A step is left out if the refutation after it doesn't use its word.

use std::collections::HashMap;

type Word = Vec<u8>;
type Set = [u64; 31];

/// The estimates that are tried.
const TRIES: [Look; 6] = [(200, 20.0, 1), (200, 35.0, 1), (2000, 6.0, 1), (2000, 10.0, 1), (200, 10.0, 6), (200, 20.0, 6)];

struct Problem {
    words: Vec<Word>,
    index: HashMap<Word, usize>,
    /// The words that serve a demand, in the order of the Lean program.
    row: Vec<Vec<usize>>,
    /// The demands of a word.
    asks: Vec<Vec<usize>>,
    /// How many words of a table serve a demand.
    quota: Vec<u8>,
    gone: Vec<usize>,
}

#[derive(Clone)]
struct State {
    /// The words known to serve a demand.
    served: Vec<[u16; 2]>,
    count: Vec<u8>,
    /// Demands that may have one possible word or none.
    low: Vec<u16>,
    /// How many of its words are still possible.
    live: Vec<u8>,
    /// How many reasons there are that a word isn't possible, or is known already.
    block: Vec<u8>,
    known: Vec<bool>,
    /// The words of the start need no reason.
    base: Vec<bool>,
}

/// How many demands are tried at a branch, the forced words that count as one halving, and how many are tried one step further.
type Look = (usize, f64, usize);

/// A refutation: its demands, and the words that it uses.
type Proof = (Vec<usize>, Set);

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

fn has(s: &Set, w: usize) -> bool {
    s[w / 64] >> (w % 64) & 1 == 1
}

fn join(a: &mut Set, b: &Set) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x |= y);
}

impl Problem {
    fn new(gone: &[Word]) -> Problem {
        let mut words = vec![];
        grow(&mut vec![], &mut words);
        let index: HashMap<Word, usize> = words.iter().cloned().zip(0..).collect();
        let mut row = vec![vec![]; words.len()];
        let mut asks = vec![vec![]; words.len()];
        for d in 1..words.len() {
            let (m, u) = (words[d][0], &words[d][1..]);
            row[d].push(index[u]);
            row[d].extend((0..=u.len()).map(|i| index[&[&u[..i], &[m], &u[i..]].concat()]));
            row[d].iter().for_each(|&w| asks[w].push(d));
        }
        let gone: Vec<usize> = gone.iter().map(|g| index[g]).collect();
        let mut quota = vec![1; words.len()];
        gone.iter().for_each(|&g| asks[g].iter().for_each(|&d| quota[d] += 1));
        assert!(quota.iter().all(|&q| q <= 2), "two absent words serve the same demand");
        Problem { words, index, row, asks, quota, gone }
    }

    fn start(&self, words: &[usize]) -> State {
        let n = self.words.len();
        let live = self.row.iter().map(|r| r.len() as u8).collect();
        let mut s = State { served: vec![[0; 2]; n], count: vec![0; n], low: vec![], live, block: vec![0; n], known: vec![false; n], base: vec![false; n] };
        self.gone.iter().for_each(|&g| self.shut(&mut s, g));
        for &w in words {
            assert!(s.block[w] == 0, "the words of the start don't fit");
            s.base[w] = true;
            self.add(&mut s, w);
        }
        s
    }

    fn shut(&self, s: &mut State, w: usize) {
        s.block[w] += 1;
        if s.block[w] == 1 {
            for &d in &self.asks[w] {
                s.live[d] -= 1;
                if s.live[d] < 2 {
                    s.low.push(d as u16);
                }
            }
        }
    }

    fn add(&self, s: &mut State, w: usize) {
        s.known[w] = true;
        self.shut(s, w);
        for &d in &self.asks[w] {
            s.served[d][s.count[d] as usize] = w as u16;
            s.count[d] += 1;
            if s.count[d] == self.quota[d] {
                self.row[d].iter().for_each(|&v| self.shut(s, v));
            }
        }
    }

    fn open(&self, s: &State, d: usize) -> bool {
        d > 0 && s.count[d] < self.quota[d]
    }

    /// The words that explain why the other words of a demand aren't possible: few of them.
    fn why(&self, s: &State, d: usize) -> Set {
        let mut r = [0; 31];
        for &v in &self.row[d] {
            if s.block[v] == 0 || s.base[v] || self.gone.contains(&v) {
                continue;
            }
            let mut choices: Vec<Vec<usize>> = self.asks[v].iter().filter(|&&e| !self.open(s, e)).map(|&e| s.served[e][..s.count[e] as usize].iter().map(|&w| w as usize).collect()).collect();
            if s.known[v] {
                choices.push(vec![v]);
            }
            let best = choices.into_iter().min_by_key(|c| c.iter().filter(|&&w| !s.base[w] && !has(&r, w)).count()).unwrap();
            best.iter().filter(|&&w| !s.base[w]).for_each(|&w| r[w / 64] |= 1 << (w % 64));
        }
        r
    }

    /// Serves all demands with one possible word. The result is the words, or a demand without one.
    fn force(&self, s: &mut State, explain: bool) -> (Vec<(usize, usize, Set)>, Option<usize>) {
        let mut done = vec![];
        loop {
            // The first one of all, as the order decides which steps are needed in the end.
            let mut low = std::mem::take(&mut s.low);
            low.retain(|&d| self.open(s, d as usize) && s.live[d as usize] < 2);
            if let Some(&d) = low.iter().filter(|&&d| s.live[d as usize] == 0).min() {
                return (done, Some(d as usize));
            }
            let next = low.iter().min().map(|&d| d as usize);
            s.low = low;
            let Some(d) = next else { return (done, None) };
            let w = *self.row[d].iter().find(|&&w| s.block[w] == 0).unwrap();
            done.push((d, w, if explain { self.why(s, d) } else { [0; 31] }));
            self.add(s, w);
        }
    }

    /// A refutation, or a table.
    fn refute(&self, mut s: State, look: Look, limit: usize) -> Result<Proof, Option<State>> {
        let (done, dead) = self.force(&mut s, true);
        let mut proof = match dead {
            Some(d) => (vec![d], self.why(&s, d)),
            None => self.branch(s, look, limit)?,
        };
        for (d, w, why) in done.into_iter().rev() {
            if has(&proof.1, w) {
                proof.0.insert(0, d);
                proof.1[w / 64] &= !(1 << (w % 64));
                join(&mut proof.1, &why);
            }
        }
        Ok(proof)
    }

    fn live(&self, s: &State, d: usize) -> Vec<usize> {
        self.row[d].iter().copied().filter(|&w| s.block[w] == 0).collect()
    }

    /// The demands with the fewest words, those first that leave the least to do.
    fn rank(&self, s: &State, look: Look) -> Vec<(f64, usize)> {
        let mut ds: Vec<usize> = (1..self.words.len()).filter(|&d| self.open(s, d)).collect();
        ds.sort_by_key(|&d| s.live[d]);
        ds.truncate(look.0);
        let mut r: Vec<(f64, usize)> = ds.into_iter().map(|d| (self.live(s, d).into_iter().map(|w| {
            let mut t = s.clone();
            self.add(&mut t, w);
            let (done, dead) = self.force(&mut t, false);
            if dead.is_some() { 0.02 } else { 0.5f64.powf(done.len() as f64 / look.1) }
        }).sum(), d)).collect();
        r.sort_by(|a, b| a.partial_cmp(b).unwrap());
        r
    }

    fn branch(&self, s: State, look: Look, limit: usize) -> Result<Proof, Option<State>> {
        let mut best = self.rank(&s, look);
        if best.is_empty() {
            return Err(Some(s));
        }
        if look.2 > 1 {
            best.truncate(look.2);
            for (score, d) in &mut best {
                *score = self.live(&s, *d).into_iter().map(|w| {
                    let mut t = s.clone();
                    self.add(&mut t, w);
                    match self.force(&mut t, false).1 {
                        Some(_) => 0.0,
                        None => 0.02 + self.rank(&t, look).first().map_or(0.0, |x| x.0),
                    }
                }).sum();
            }
            best.sort_by(|a, b| a.partial_cmp(b).unwrap());
        }
        let d = best[0].1;
        let mut proof = (vec![d], self.why(&s, d));
        for w in self.live(&s, d) {
            let mut t = s.clone();
            self.add(&mut t, w);
            if proof.0.len() >= limit {
                return Err(None);
            }
            let mut p = self.refute(t, look, limit - proof.0.len())?;
            if !has(&p.1, w) {
                return Ok(p);
            }
            p.1[w / 64] &= !(1 << (w % 64));
            proof.0.append(&mut p.0);
            join(&mut proof.1, &p.1);
        }
        Ok(proof)
    }

    /// The words of a signature, with the single letters.
    fn words_of(&self, signature: &str) -> Vec<usize> {
        let mut out: Vec<Word> = (0..6).map(|x| vec![x]).collect();
        let mut code = signature.bytes();
        for a in 0..6u8 {
            for b in a + 1..6 {
                for c in b + 1..6 {
                    match code.next().expect("20 letters") {
                        b'x' => out.extend([vec![a, c, b], vec![b, a, c], vec![b, c, a], vec![c, a, b]]),
                        m => {
                            let m = m - b'0';
                            let r: Word = IntoIterator::into_iter([a, b, c]).filter(|&x| x != m).collect();
                            assert!(r.len() == 2, "no letter for the middle");
                            out.extend([vec![r[0], m, r[1]], vec![r[1], m, r[0]]]);
                        }
                    }
                }
            }
        }
        out.iter().map(|w| self.index[w]).collect()
    }
}

/// Whether the demands are a refutation, by the program of the kernel.
fn check(p: &Problem, start: &[usize], steps: &[usize]) -> bool {
    let mut stack = vec![p.start(start)];
    for &d in steps {
        let Some(s) = stack.pop() else { return false };
        if !p.open(&s, d) {
            return false;
        }
        for &w in p.row[d].iter().rev() {
            if s.block[w] == 0 {
                let mut t = s.clone();
                p.add(&mut t, w);
                stack.push(t);
            }
        }
    }
    stack.is_empty()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let gone: Vec<Word> = args[1].split(',').filter(|&w| w != "-").map(|w| w.bytes().map(|b| b - b'0').collect()).collect();
    let p = Problem::new(&gone);
    for signature in &args[2..] {
        let start = p.words_of(signature);
        let mut best: Option<Vec<usize>> = None;
        let mut table = None;
        for look in TRIES {
            let limit = best.as_ref().map_or(usize::MAX, |b| b.len());
            match p.refute(p.start(&start), look, limit) {
                Ok((steps, _)) => {
                    eprintln!("{signature} {look:?}: {} steps", steps.len());
                    assert!(check(&p, &start, &steps));
                    if steps.len() < limit {
                        best = Some(steps);
                    }
                }
                Err(None) => (),
                Err(Some(s)) => {
                    table = Some(s);
                    break;
                }
            }
        }
        match (table, best) {
            (Some(s), _) => println!("{signature} table {:?}", (0..p.words.len()).filter(|&w| s.known[w]).collect::<Vec<_>>()),
            (_, Some(steps)) => {
                println!("{signature} steps {}", steps.len());
                for line in steps.chunks(36) {
                    println!("  0x1{},", line.iter().map(|d| format!("{d:03x}")).collect::<String>());
                }
            }
            _ => unreachable!(),
        }
    }
}
