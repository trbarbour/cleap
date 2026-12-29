//! Certificates that no table for six fields has the empty word and one absent word `p` as its extra words, for a word `p` of
//! two or of four letters (step REP149, Cleap/Bridge/REP149Open.lean).
//!
//! Nothing trusts this program: the kernel checks what it writes. It writes Lean modules into a directory:
//!
//!     rustc -O -o /tmp/certificate149 scripts/rep149/certificate.rs
//!     /tmp/certificate149 01 Two Cleap/Tests
//!     /tmp/certificate149 0123 Four Cleap/Tests REP149TwoStarts
//!
//! 1. A search from the single letters serves all demands with at most two letters besides the field. Its ends are the
//!    *arrangements*: which of three letters is in the middle. One of those that differ only in names, or in the direction, is
//!    a *start*.
//! 2. Each start is refuted by a search of its own. Several estimates are tried, and the shortest result is kept.
//! 3. The results are cut into parts that the kernel can check one by one.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

type Word = Vec<u8>;

/// The greatest number of steps of a part, of numbers in one theorem, and of numbers in one module. A theorem takes the kernel
/// about 15 s to begin with, and then 1.8 s for 1,000 numbers.
const PART: usize = 1000;
const CHUNK: usize = 12_800;
const MODULE: usize = 55_000;
/// The estimates that are tried: the scale, and how many demands are looked at.
const TRIES: [(f64, usize); 4] = [(30.0, 60), (20.0, 100), (30.0, 200), (45.0, 200)];

/// The words and demands have the same numbers: the demand of `m` and `u` is the word `m :: u`.
struct Problem {
    words: Vec<Word>,
    index: HashMap<Word, usize>,
    /// The words that serve a demand, in the order of the Lean program.
    row: Vec<Vec<usize>>,
    /// The demands of a word.
    asks: Vec<Vec<usize>>,
    /// Whether `p` serves the demand. Such a demand has exactly two words, and all others have one.
    two: Vec<bool>,
    p: usize,
}

#[derive(Clone)]
struct State {
    known: Vec<bool>,
    /// How many known words serve a demand.
    served: Vec<u8>,
    /// How many reasons there are that a word isn't in the table.
    block: Vec<u8>,
    /// How many words that aren't known can still serve a demand.
    live: Vec<u8>,
    /// Whether three known words serve one demand.
    over: bool,
}

/// A search. The children of a branch are in the order of the live words.
#[derive(Clone)]
enum Tree {
    /// Three words serve a demand of `p`.
    Third,
    /// The known set with this number.
    Known(usize),
    /// Fewer than two words can serve this demand of `p`.
    Starved(usize),
    Branch(usize, Vec<Tree>),
}

/// A demand with one word that is possible: which of its live words it is.
type Forced = (usize, Vec<bool>);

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

fn image(names: &[u8], back: bool, w: &[u8]) -> Word {
    let mut v: Word = w.iter().map(|&x| names[x as usize]).collect();
    if back {
        v.reverse();
    }
    v
}

fn size(tree: &Tree) -> usize {
    match tree {
        Tree::Branch(_, trees) => 1 + trees.iter().map(size).sum::<usize>(),
        _ => 1,
    }
}

impl Problem {
    fn new(p: &Word) -> Problem {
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
        let p = index[p];
        let mut two = vec![false; words.len()];
        asks[p].iter().for_each(|&d| two[d] = true);
        Problem { words, index, row, asks, two, p }
    }

    /// The state with some known words.
    fn state(&self, words: impl IntoIterator<Item = usize>) -> State {
        let n = self.words.len();
        let live = self.row.iter().map(|r| r.len() as u8).collect();
        let mut s = State { known: vec![false; n], served: vec![0; n], block: vec![0; n], live, over: false };
        s.block[self.p] = 1;
        self.asks[self.p].iter().for_each(|&d| s.live[d] -= 1);
        for w in words {
            if !s.known[w] {
                assert!(s.block[w] == 0);
                self.add(&mut s, w);
            }
        }
        s
    }

    fn add(&self, s: &mut State, w: usize) {
        s.known[w] = true;
        for &d in &self.asks[w] {
            s.served[d] += 1;
            if s.served[d] == 1 && !self.two[d] {
                for &v in &self.row[d] {
                    s.block[v] += 1;
                    if s.block[v] == 1 && v != w {
                        self.asks[v].iter().for_each(|&e| s.live[e] -= 1);
                    }
                }
            }
            s.over |= s.served[d] == 3;
        }
    }

    /// The words that the Lean program puts into a branch.
    fn live(&self, s: &State, d: usize) -> Vec<usize> {
        self.row[d].iter().copied().filter(|&w| !s.known[w] && s.block[w] == 0).collect()
    }

    /// Whether the word would be the third one of a demand of `p`.
    fn third(&self, s: &State, w: usize) -> bool {
        self.asks[w].iter().any(|&d| self.two[d] && s.served[d] >= 2)
    }

    fn starved(&self, s: &State, d: usize) -> bool {
        self.row[d].iter().filter(|&&w| s.known[w] || s.block[w] == 0).count() < 2
    }

    /// All that follows without a choice.
    fn follow(&self, s: &mut State) -> (Vec<Forced>, Option<Tree>) {
        let mut steps = vec![];
        loop {
            if s.over {
                return (steps, Some(Tree::Third));
            }
            let starved = |s: &State| self.asks[self.p].iter().copied().find(|&d| self.starved(s, d));
            if let Some(d) = starved(s) {
                return (steps, Some(Tree::Starved(d)));
            }
            let mut found = false;
            for d in 1..self.row.len() {
                if s.served[d] == 0 && s.live[d] <= 5 {
                    let live = self.live(s, d);
                    let ok: Vec<bool> = live.iter().map(|&w| !self.third(s, w)).collect();
                    match ok.iter().filter(|&&b| b).count() {
                        0 => return (steps, Some(Tree::Branch(d, vec![Tree::Third; live.len()]))),
                        1 => {
                            self.add(s, live[ok.iter().position(|&b| b).unwrap()]);
                            steps.push((d, ok));
                            found = true;
                            if starved(s).is_some() {
                                break;
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !found {
                return (steps, None);
            }
        }
    }

    /// About how much is still to be found out.
    fn rest(&self, s: &State) -> f64 {
        let weight = |d: usize| match s.live[d] {
            0 | 1 => 0.0,
            2 => 0.55,
            3 => 0.8,
            4 => 0.95,
            _ => 1.0,
        };
        (1..self.row.len()).filter(|&d| s.served[d] == 0).map(weight).sum()
    }

    /// The demand with at most `long` letters with the least estimate of the work after it, and for each of its words what follows.
    fn choose(&self, s: &State, long: usize, (scale, look): (f64, usize)) -> (usize, Vec<(State, Vec<Forced>, Option<Tree>)>) {
        let open = |&d: &usize| s.served[d] == 0 && self.words[d].len() <= long;
        let mut demands: Vec<(u8, usize)> = (1..self.row.len()).filter(open).map(|d| (s.live[d], d)).collect();
        demands.sort();
        let here = self.rest(s);
        let mut best: Option<(f64, usize, Vec<_>)> = None;
        for &(_, d) in demands.iter().take(look) {
            let (mut cost, mut next) = (0.0, vec![]);
            for w in self.live(s, d) {
                let mut t = s.clone();
                self.add(&mut t, w);
                let (steps, end) = self.follow(&mut t);
                cost += if end.is_some() { 0.01 } else { ((self.rest(&t) - here) / scale).exp2() };
                next.push((t, steps, end));
                if best.as_ref().is_some_and(|b| cost >= b.0) {
                    break;
                }
            }
            if best.as_ref().is_none_or(|b| cost < b.0) {
                best = Some((cost, d, next));
            }
        }
        let (_, d, next) = best.expect("all demands are served: this is a table");
        (d, next)
    }

    fn wrap(steps: Vec<Forced>, tree: Tree) -> Tree {
        steps.into_iter().rev().fold(tree, |t, (d, ok)| {
            let mut t = Some(t);
            Tree::Branch(d, ok.iter().map(|&b| if b { t.take().unwrap() } else { Tree::Third }).collect())
        })
    }

    fn search(&self, s: &State, by: (f64, usize)) -> Tree {
        let (d, next) = self.choose(s, 6, by);
        let trees = next.into_iter().map(|(t, steps, end)| {
            let end = end.unwrap_or_else(|| self.search(&t, by));
            Problem::wrap(steps, end)
        });
        Tree::Branch(d, trees.collect())
    }

    fn with(&self, s: &State, w: usize) -> State {
        let mut t = s.clone();
        self.add(&mut t, w);
        t
    }

    /// Whether the tree refutes the state.
    fn check(&self, s: &State, tree: &Tree, known: &[BTreeSet<usize>]) -> bool {
        match tree {
            Tree::Third => s.over,
            Tree::Known(i) => known[*i].iter().all(|&w| s.known[w]),
            Tree::Starved(d) => self.starved(s, *d),
            Tree::Branch(d, trees) => {
                let live = self.live(s, *d);
                s.served[*d] == 0
                    && live.len() == trees.len()
                    && live.iter().zip(trees).all(|(&w, t)| self.check(&self.with(s, w), t, known))
            }
        }
    }

    /// The tree without the choices that it doesn't need: what follows after one of the words is often enough.
    fn trim(&self, s: &State, tree: Tree, known: &[BTreeSet<usize>]) -> Tree {
        let Tree::Branch(d, trees) = tree else { return tree };
        if let [one] = &trees.iter().filter(|t| !matches!(t, Tree::Third)).collect::<Vec<_>>()[..] {
            if self.check(s, one, known) {
                return self.trim(s, (*one).clone(), known);
            }
        }
        let live = self.live(s, d);
        assert_eq!(live.len(), trees.len());
        let trees: Vec<Tree> = live.iter().zip(trees).map(|(&w, t)| self.trim(&self.with(s, w), t, known)).collect();
        match trees.iter().find(|t| self.check(s, t, known)) {
            Some(t) => t.clone(),
            None => Tree::Branch(d, trees),
        }
    }

    /// The search from the single letters, with the arrangement at each end. A choice with one way out comes first.
    fn arrange(&self, s: &State, ends: &mut Vec<BTreeSet<usize>>) -> Tree {
        let (d, next) = self.choose(s, 6, (30.0, 100));
        if next.iter().filter(|n| n.2.is_none()).count() < 2 {
            let trees = next.into_iter().map(|(t, steps, end)| {
                let end = end.unwrap_or_else(|| self.arrange(&t, ends));
                Problem::wrap(steps, end)
            });
            return Tree::Branch(d, trees.collect());
        }
        if (1..self.row.len()).all(|d| s.served[d] > 0 || self.words[d].len() > 3) {
            ends.push((0..self.words.len()).filter(|&w| s.known[w] && self.words[w].len() < 4).collect());
            return Tree::Known(ends.len() - 1);
        }
        let (d, next) = self.choose(s, 3, (30.0, 60));
        let trees = next.into_iter().map(|(t, steps, end)| {
            let end = end.unwrap_or_else(|| self.arrange(&t, ends));
            Problem::wrap(steps, end)
        });
        Tree::Branch(d, trees.collect())
    }

    /// Some words of the end from which all others follow without a choice.
    fn core(&self, end: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut core = end.clone();
        for w in end.iter().rev().filter(|&&w| self.words[w].len() > 1) {
            core.remove(w);
            let mut s = self.state(core.iter().copied());
            if self.follow(&mut s).1.is_none() && end.iter().any(|&v| !s.known[v]) {
                core.insert(*w);
            }
        }
        core
    }

    /// Cuts off the parts with at most `PART` steps. A part begins with the words of its state. Their numbers begin with `from`.
    fn cut(&self, s: &State, tree: Tree, from: usize, parts: &mut Vec<(Vec<usize>, Tree)>) -> Tree {
        let n = size(&tree);
        if n <= PART && n > 12 {
            parts.push(((0..self.words.len()).filter(|&w| s.known[w]).collect(), tree));
            return Tree::Known(from + parts.len() - 1);
        }
        let Tree::Branch(d, trees) = tree else { return tree };
        let live = self.live(s, d);
        Tree::Branch(d, live.iter().zip(trees).map(|(&w, t)| self.cut(&self.with(s, w), t, from, parts)).collect())
    }

    /// The numbers of the certificate. The known sets begin with the triples.
    fn write(&self, s: &State, tree: &Tree, triples: &[[usize; 3]], out: &mut Vec<usize>) {
        match tree {
            Tree::Third => {
                let i = triples.iter().position(|t| t.iter().all(|&w| s.known[w])).expect("a triple");
                out.push(4 * i + 3);
            }
            Tree::Known(i) => out.push(4 * (triples.len() + i) + 3),
            Tree::Starved(d) => out.push(4 * d + 2),
            Tree::Branch(d, trees) => {
                out.push(4 * d);
                let live = self.live(s, *d);
                assert_eq!(live.len(), trees.len());
                live.iter().zip(trees).for_each(|(&w, t)| self.write(&self.with(s, w), t, triples, out));
            }
        }
    }
}

/// A list of numbers with 13 bits each, for `Reuse.read 13`.
fn packed(name: &str, note: &str, numbers: &[usize]) -> String {
    let line = |ns: &[usize]| {
        assert!(ns.iter().all(|&n| n < 1 << 13));
        let bits = ns.iter().map(|n| format!("{n:013b}")).collect::<String>();
        let bits = format!("{}1{bits}", "0".repeat((4 - (bits.len() + 1) % 4) % 4));
        let hex = (0..bits.len()).step_by(4).map(|i| format!("{:x}", u8::from_str_radix(&bits[i..i + 4], 2).unwrap()));
        format!("  0x{}", hex.collect::<String>())
    };
    let lines: Vec<String> = numbers.chunks(36).map(line).collect();
    format!("/-- {note} -/\ndef {name} : List Nat := read 13 [\n{}]\n", lines.join(",\n"))
}

/// The sets of words, with 0 after each.
fn ended<'a>(sets: impl IntoIterator<Item = &'a Vec<usize>>) -> Vec<usize> {
    sets.into_iter().flat_map(|s| s.iter().copied().chain([0])).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [p, name, dir, before @ ..] = &args[..] else { panic!("the word, the name of the modules, and the directory") };
    let word: Word = p.bytes().map(|b| b - b'0').collect();
    let p = Problem::new(&word);
    let letters: Vec<usize> = (0..6u8).map(|x| p.index[&vec![x]]).collect();

    // Three words for one demand of `p`, in the order of the Lean program.
    let mut triples: Vec<[usize; 3]> = vec![];
    for &d in &p.asks[p.p] {
        let ws: Vec<usize> = p.row[d].iter().copied().filter(|&w| w != p.p).collect();
        for i in 0..ws.len() {
            for j in i + 1..ws.len() {
                triples.extend((j + 1..ws.len()).map(|k| [ws[i], ws[j], ws[k]]));
            }
        }
    }

    // The arrangements, and one start for all that differ only in names.
    let root = p.state(letters.iter().copied());
    let mut ends = vec![];
    let top = p.arrange(&root, &mut ends);
    let same: Vec<(Word, bool)> = p.words.iter().filter(|w| w.len() == 6).flat_map(|s| [(s.clone(), false), (s.clone(), true)])
        .filter(|(s, back)| image(s, *back, &word) == word).collect();
    let mut starts: Vec<BTreeSet<usize>> = vec![];
    // For each end the start, the word with the names, and the direction.
    let mut maps: Vec<usize> = vec![];
    let mut known = vec![];
    for end in &ends {
        let find = |start: &BTreeSet<usize>| {
            same.iter().find(|(s, back)| start.iter().all(|&w| end.contains(&p.index[&image(s, *back, &p.words[w])])))
        };
        let (i, (s, back)) = match starts.iter().enumerate().find_map(|(i, start)| Some((i, find(start)?))) {
            Some(x) => x,
            None => {
                starts.push(p.core(end));
                (starts.len() - 1, &same[0])
            }
        };
        known.push(starts[i].iter().map(|&w| p.index[&image(s, *back, &p.words[w])]).collect());
        maps.extend([i, p.index[s], usize::from(*back)]);
    }
    let top = p.trim(&root, top, &known);
    assert!(p.check(&root, &top, &known));
    let bare = |s: &BTreeSet<usize>| s.iter().copied().filter(|w| !letters.contains(w)).collect::<Vec<usize>>();
    eprintln!("{} arrangements, {} starts, {} steps", ends.len(), starts.len(), size(&top));
    eprintln!("words of the starts: {:?}", starts.iter().map(BTreeSet::len).collect::<Vec<_>>());

    // The searches. Of two that are equally short the first one counts, so the result doesn't depend on the threads.
    let next = AtomicUsize::new(0);
    let jobs: Vec<(usize, usize)> = (0..starts.len()).flat_map(|i| (0..TRIES.len()).map(move |t| (i, t))).collect();
    let found: Mutex<Vec<Option<(usize, usize, Tree)>>> = Mutex::new(vec![None; starts.len()]);
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| loop {
                let Some(&(i, by)) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) else { return };
                let root = p.state(starts[i].iter().copied());
                let mut s = root.clone();
                let (steps, end) = p.follow(&mut s);
                let end = end.unwrap_or_else(|| p.trim(&s, p.search(&s, TRIES[by]), &[]));
                let tree = p.trim(&root, Problem::wrap(steps, end), &[]);
                assert!(p.check(&root, &tree, &[]));
                let mut found = found.lock().unwrap();
                let n = size(&tree);
                if found[i].as_ref().is_none_or(|t| (t.0, t.1) > (n, by)) {
                    found[i] = Some((n, by, tree));
                }
            });
        }
    });
    let trees: Vec<Tree> = found.into_inner().unwrap().into_iter().map(|t| t.unwrap().2).collect();
    eprintln!("steps for each start: {:?}", trees.iter().map(size).collect::<Vec<_>>());

    // The parts. Several make one theorem.
    let mut parts = vec![];
    let mut last = vec![];
    for (start, tree) in starts.iter().zip(trees) {
        let s = p.state(start.iter().copied());
        let tree = p.cut(&s, tree, 0, &mut parts);
        let mut steps = vec![];
        p.write(&s, &tree, &triples, &mut steps);
        last.push((bare(start), steps));
    }
    let written = |parts: Vec<(Vec<usize>, Tree)>| -> Vec<(Vec<usize>, Vec<usize>)> {
        let one = |(ws, tree): (Vec<usize>, Tree)| {
            let mut steps = vec![];
            p.write(&p.state(ws.iter().copied()), &tree, &triples, &mut steps);
            (ws.into_iter().filter(|w| !letters.contains(w)).collect(), steps)
        };
        parts.into_iter().map(one).collect()
    };
    let parts = written(parts);
    let mut most = vec![];
    let top = p.cut(&root, top, maps.len() / 3, &mut most);
    let most = written(most);
    let group = |sets: &[(Vec<usize>, Vec<usize>)]| {
        let mut groups: Vec<Vec<usize>> = vec![];
        let mut full = CHUNK + 1;
        for (i, (ws, steps)) in sets.iter().enumerate() {
            let n = ws.len() + 1 + steps.len();
            if full + n > CHUNK {
                groups.push(vec![]);
                full = 0;
            }
            groups.last_mut().unwrap().push(i);
            full += n;
        }
        groups
    };
    let theorem = |sets: &[(Vec<usize>, Vec<usize>)], of: &[usize], tag: &str, i: usize, check: &str| {
        // The search begins with the last start.
        let steps: Vec<usize> = of.iter().rev().flat_map(|&i| sets[i].1.iter().copied()).collect();
        let starts = ended(of.iter().map(|&i| &sets[i].0));
        let text = format!("{}\n{}\ntheorem {tag}Done{i} : {check} {tag}Starts{i} {tag}Steps{i} = true := by decide +kernel\n",
            packed(&format!("{tag}Starts{i}"), &format!("The known sets of theorem `{tag}Done{i}`, with 0 after each."), &starts),
            packed(&format!("{tag}Steps{i}"), "Their certificate.", &steps));
        (text, starts.len() + steps.len())
    };
    let groups = group(&parts);
    let texts: Vec<(String, usize)> =
        groups.iter().enumerate().map(|(i, of)| theorem(&parts, of, "part", i, "check first")).collect();
    let mut modules: Vec<(String, usize, usize)> = vec![];
    for (text, n) in texts {
        if modules.last().is_none_or(|m| m.1 + n > MODULE) {
            modules.push((String::new(), 0, 0));
        }
        let m = modules.last_mut().unwrap();
        write!(m.0, "\n{text}").unwrap();
        m.1 += n;
        m.2 += 1;
    }
    let about = "doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP149.md. From `scripts/rep149/certificate.rs`; nothing relies on\nhow it was found.";
    let head = |module: &str, import: &str, title: &str, rest: &str| format!(
        "import Cleap.Tests.{import}\n\n/-!\n# Cleap.Tests.{module}: {title} (step REP149)\n\n{about} {rest}\n-/\n\nnamespace Cleap.Tests.REP149.{name}\n\n\
         open Cleap.Trace.Obs.FieldsEnv Reuse\n\nset_option Elab.async false\nset_option maxRecDepth 100000\n");
    let length = if word.len() == 2 { "two" } else { "four" };
    // The module that the first one imports, so that all of them are built in a row.
    let mut import = before.first().cloned().unwrap_or("REP149Data".to_string());
    let count = modules.len();
    for (i, (text, _, _)) in modules.iter().enumerate() {
        let module = format!("REP149{name}{}", i + 1);
        let title = format!("an absent word of {length} letters, certificates {} of {count}", i + 1);
        let rest = "Each theorem says that\nthe kernel refutes some known sets of words. The modules import each other in a row, so that only one of them is built at a\ntime.";
        std::fs::write(format!("{dir}/{module}.lean"), format!("{}{text}\nend Cleap.Tests.REP149.{name}\n", head(&module, &import, &title, rest))).unwrap();
        import = module;
    }

    // The end: all parts, the starts, and the search for the arrangements.
    let module = format!("REP149{name}Starts");
    let mut text = head(&module, &import, &format!("an absent word of {length} letters, the arrangements"),
        "The parts\nrefute each start, and the names of the starts reach all arrangements.");
    let pieces = |tag: &str, n: usize| {
        let pairs: Vec<String> = (0..n).map(|i| format!("({tag}Starts{i}, {tag}Steps{i})")).collect();
        let lines: Vec<String> = pairs.chunks(4).map(|c| format!("  {}", c.join(", "))).collect();
        lines.join(",\n")
    };
    let dones = |tag: &str, n: usize| {
        let all: Vec<String> = (0..n).map(|i| format!("{tag}Done{i}")).collect();
        all.chunks(9).map(|c| format!("    {}", c.join(", "))).collect::<Vec<_>>().join(",\n")
    };
    let list = |tag: &str, n: usize, check: &str, note: &str| format!(
        "\n/-- {note} -/\ndef {tag}s : List (List Nat × List Nat) := [\n{}]\n\ntheorem {tag}s_done : ∀ p ∈ {tag}s, {check} p.1 p.2 = true := by\n  \
         simp only [{tag}s, List.forall_mem_cons]\n  exact ⟨\n{}, nofun⟩\n", pieces(tag, n), dones(tag, n));
    text += &list("part", groups.len(), "check first", "The parts, with their certificates.");
    let groups = group(&last);
    text += "\n/-- What the parts say, to look up. -/\nnoncomputable def known : Tree Nat := after (sets parts)\n";
    for (i, of) in groups.iter().enumerate() {
        text += &format!("\n{}", theorem(&last, of, "start", i, "check known").0);
    }
    text += &list("start", groups.len(), "check known", "The starts, with their certificates.");
    let mut steps = vec![];
    p.write(&root, &top, &triples, &mut steps);
    text += &format!("\n{}\n/-- The arrangements. -/\ndef ends : List (List Nat) := images p (sets starts) maps\n\n\
        /-- What the starts say about them, to look up. -/\nnoncomputable def named : Tree Nat := after ends\n",
        packed("maps", "For each arrangement the start, the word with its names, and the direction.", &maps));
    let groups = group(&most);
    for (i, of) in groups.iter().enumerate() {
        text += &format!("\n{}", theorem(&most, of, "top", i, "check named").0);
    }
    text += &list("top", groups.len(), "check named", "Parts of the search for the arrangements, with their certificates.");
    text += &format!("\n{}\ntheorem closed : check (after (ends ++ sets tops)) [0] last = true := by decide +kernel\n\n\
        end Cleap.Tests.REP149.{name}\n", packed("last", "The rest of this search.", &steps));
    std::fs::write(format!("{dir}/{module}.lean"), text).unwrap();
    eprintln!("{} triples, {} parts, {} numbers in them, {} for the starts, {} parts for the arrangements, {} steps after them, {count} modules",
        triples.len(), parts.len(), parts.iter().map(|x| x.0.len() + 1 + x.1.len()).sum::<usize>(),
        last.iter().map(|x| x.1.len()).sum::<usize>(), most.len(), steps.len());
}
