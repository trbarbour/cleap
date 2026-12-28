// Step REP126: find the certificates for the claims in a file. Nothing relies on this program: a wrong certificate makes the
// check in Lean fail. It can't make it accept a claim that some table contradicts.
//
//     rustc --edition 2021 -O -o /tmp/certificate126 scripts/rep126/certificate.rs
//     /tmp/certificate126 scripts/rep126/claims.txt 5 > /tmp/claims.lean     # 10 seconds on four cores
//
// The letters are 0 to 5, by their places in the order of the pairs. A demand is a letter m and a word u without it. A table
// has one word for each demand, that is, a word that is u once m is taken out, and one more for each absent word that would
// serve it. The demands of the absent words are quiet: they are left out, but for those for which a claim chooses the words.
//
// Each line of the file is a claim, `gone | known | no | pick | more | less`, with words divided by commas. The claim: no
// table that lacks the words `gone` has the words `known` and none of `no`. With `*` before
// `gone` it is about all tables that lack some of these words or none. `pick` has the demands with a choice, each a letter
// and an absent word, such as `4:4321`. `more` and `less` are words that earlier claims show to be in the table or not.
// `#` begins a remark.
//
// The search is that of step REP121: it takes a demand with one possible word at once. Otherwise it tries some open demands and
// keeps the one after whose words the most is settled. When a branch fails, the steps that the failure doesn't need are left
// out. Of a few settings the shortest certificate is kept.

use std::collections::HashMap;

type Word = Vec<u8>;

#[derive(Clone)]
struct Problem {
    letters: u8,
    words: Vec<Word>, // in alphabetic order, so the place is the number that Lean gives the word
    index: HashMap<Word, usize>,
    serves: Vec<Vec<usize>>,     // for each demand m u, by the number of the word m u, the words that serve it
    demands_of: Vec<Vec<usize>>, // for each word the demands that it serves, without the quiet ones
    quiet: Vec<bool>,            // the demands that are left out
    no: Vec<bool>,               // the words that the table hasn't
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
    let none = vec![false; words.len()];
    Problem { letters, words, index, serves, demands_of, quiet: none.clone(), no: none }
}

#[derive(Clone)]
struct State {
    open: Vec<bool>,                    // words that can still be taken
    options: Vec<usize>,                // how many of them there are for each demand
    server: Vec<Option<usize>>,         // a word that serves a demand
    time: Vec<usize>,                   // when a word was taken; 0 for the words at the start
    trail: Vec<(Option<usize>, usize)>, // the demand (none for a choice) and its word
}

/// A demand, with a branch for each word that shares no demand with those that are there. The number 1 is no demand: the state
/// is refuted by a claim of its own.
#[derive(Clone)]
struct Tree(usize, Vec<(usize, Tree)>);

type Reason = (Tree, Vec<bool>); // a refutation, and the words that it needs

impl Problem {
    /// The word `v` can't be taken any more. Returns a demand that is left without a word, if there is one.
    fn shut(&self, s: &mut State, v: usize, queue: &mut Vec<usize>) -> Option<usize> {
        let mut failed = None;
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
        failed
    }

    fn close(&self, s: &mut State, w: usize, queue: &mut Vec<usize>) -> Option<usize> {
        let mut failed = None;
        for &d in &self.demands_of[w] {
            for &v in &self.serves[d] {
                failed = self.shut(s, v, queue).or(failed);
            }
        }
        failed
    }

    /// Leave out the demand of a letter and a word.
    fn hush(&mut self, m: u8, u: &[u8]) {
        let d = self.index[&[&[m], u].concat()];
        if !std::mem::replace(&mut self.quiet[d], true) {
            for w in std::mem::take(&mut self.serves[d]) {
                self.demands_of[w].retain(|&e| e != d);
            }
        }
    }

    /// The state with some words, which may share quiet demands or those of an absent word.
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
        let mut failed = words.iter().fold(None, |f, &w| self.close(&mut s, w, &mut queue).or(f));
        for v in (0..self.words.len()).filter(|&v| self.no[v]) {
            failed = self.shut(&mut s, v, &mut queue).or(failed);
        }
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
            if !self.no[*v] && !by.iter().any(|&w| needed[w] || s.time[w] == 0) {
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
                tree = Tree(d, vec![(w, tree)]);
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
        let mut open: Vec<usize> = (1..self.serves.len()).filter(|&d| s.server[d].is_none() && !self.quiet[d]).collect();
        assert!(!open.is_empty(), "nothing refutes this claim");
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
            trees.push((*w, tree));
        }
        self.blame(s, demand, usize::MAX, &kept, &mut needed);
        self.wrap(s, from, (Tree(demand, trees), needed))
    }
}

fn without(m: u8, w: &[u8]) -> Word {
    w.iter().copied().filter(|&x| x != m).collect()
}

/// How many of the words are `u` without `m`.
fn among(m: u8, u: &[u8], words: &[Word]) -> usize {
    words.iter().filter(|w| without(m, w) == u).count()
}

#[derive(Clone)]
struct Claim {
    wide: bool,
    gone: Vec<Word>,
    known: Vec<Word>,
    no: Vec<Word>,
    pick: Vec<(Word, u8)>,
    more: Vec<Word>,
    less: Vec<Word>,
}

fn parse(line: &str) -> Claim {
    let word = |w: &str| -> Word { w.bytes().map(|b| b.checked_sub(b'0').filter(|&x| x < 6).expect("a letter")).collect() };
    let words = |s: &str| -> Vec<Word> { s.split(',').map(str::trim).filter(|w| !w.is_empty()).map(word).collect() };
    let (wide, line) = match line.strip_prefix('*') {
        Some(rest) => (true, rest),
        None => (false, line),
    };
    let part: Vec<&str> = line.split('|').map(str::trim).collect();
    assert_eq!(part.len(), 6, "six parts: {line}");
    let pick = part[3].split(',').filter(|d| !d.is_empty()).map(|d| {
        let (m, g) = d.trim().split_once(':').expect("a letter and a word");
        (word(g), word(m)[0])
    });
    Claim {
        wide,
        gone: words(part[0]),
        known: words(part[1]),
        no: words(part[2]),
        pick: pick.collect(),
        more: words(part[4]),
        less: words(part[5]),
    }
}

/// The words that each table has, in the order of `Parts.sure` in Cleap/Bridge/REP126Parts.lean.
fn sure(letters: u8) -> Vec<Word> {
    let mut all: Vec<Word> = vec![vec![]];
    for a in 0..letters {
        for b in a + 1..letters {
            all.push(vec![a, b]);
            all.extend((b + 1..letters).map(|c| vec![c, b, a]));
        }
    }
    all
}

/// The words with `p`, if no demand then has too many.
fn put(letters: u8, gone: &[Word], mut words: Vec<Word>, p: &Word) -> Option<Vec<Word>> {
    if words.contains(p) {
        return Some(words);
    }
    let fits = (0..letters).all(|m| {
        let u = without(m, p);
        among(m, &u, &words) <= among(m, &u, gone)
    });
    words.insert(0, p.clone());
    fits.then_some(words)
}

/// All choices of `k` words, in the order of `Pairs.picks`.
fn picks(k: usize, l: &[Word]) -> Vec<Vec<Word>> {
    if k == 0 {
        return vec![vec![]];
    }
    let Some((x, rest)) = l.split_first() else { return vec![] };
    let with = picks(k - 1, rest).into_iter().map(|p| [vec![x.clone()], p].concat());
    with.chain(picks(k, rest)).collect()
}

/// The starts of a claim, in the order of `Pairs.contexts`.
fn starts(letters: u8, c: &Claim) -> Vec<Vec<Word>> {
    let given: Vec<Word> = c.more.iter().chain(&c.known).cloned().collect();
    if c.wide {
        let mut words = sure(letters);
        given.into_iter().rev().for_each(|w| if !words.contains(&w) { words.insert(0, w) });
        return vec![words];
    }
    let Some(words) = given.iter().try_fold(sure(letters), |ws, w| put(letters, &c.gone, ws, w)) else { return vec![] };
    let mut all = vec![words];
    for (g, m) in &c.pick {
        let u = without(*m, g);
        let mut servers = vec![u.clone()];
        servers.extend((0..=u.len()).map(|i| [&u[..i], &[*m], &u[i..]].concat()));
        servers.retain(|w| ![&c.gone, &c.less, &c.no].iter().any(|l| l.contains(w)));
        let choices = picks(1 + among(*m, &u, &c.gone), &servers);
        let grow = |ws: Vec<Word>| -> Vec<Vec<Word>> {
            choices.iter().filter_map(|p| p.iter().try_fold(ws.clone(), |ws, w| put(letters, &c.gone, ws, w))).collect()
        };
        all = all.into_iter().flat_map(grow).collect();
    }
    all
}

/// The certificate of one start.
fn certificate(base: &Problem, c: &Claim, start: &[Word]) -> Tree {
    let mut p = base.clone();
    for g in &c.gone {
        for m in 0..p.letters {
            let u = without(m, g);
            if c.wide || among(m, &u, &c.gone) >= among(m, &u, start) {
                p.hush(m, &u);
            }
        }
    }
    let absent: &[Word] = if c.wide { &[] } else { &c.gone };
    absent.iter().chain(&c.less).chain(&c.no).for_each(|w| p.no[p.index[w]] = true);
    let words: Vec<usize> = start.iter().map(|w| p.index[w]).collect();
    let (s, failed) = p.start(&words);
    let tree = |(look, slope): (usize, f64)| match failed {
        Some(d) => p.dead(&s, 0, d).0,
        None => p.refute(&s, 0, look, slope).0,
    };
    let settings = [(100, 5.0), (300, 5.0), (400, 20.0), (300, 7.0), (60, 5.0)];
    settings.into_iter().map(tree).min_by_key(Tree::size).expect("a setting")
}

impl Tree {
    fn size(&self) -> usize {
        1 + self.1.iter().map(|(_, t)| t.size()).sum::<usize>()
    }

    fn write(&self, out: &mut Vec<usize>) {
        out.push(self.0);
        self.1.iter().for_each(|(_, t)| t.write(out));
    }

    /// Take out large parts until a tree is short enough. `path` has the demands above and their words, with whether there was
    /// a choice. A part becomes a claim with the chosen words: the demands above are its first steps. Parts come in the
    /// order in which the search meets them, each after its own parts.
    fn cut(&mut self, path: &mut Vec<(usize, usize, bool)>, limit: usize, parts: &mut Vec<Part>) -> Vec<Vec<usize>> {
        let choice = self.1.len() > 1;
        let mut cuts: Vec<Vec<Vec<usize>>> = vec![];
        for (w, t) in &mut self.1 {
            path.push((self.0, *w, choice));
            cuts.push(t.cut(path, limit, parts));
            path.pop();
        }
        while choice && self.size() > limit {
            let i = (0..self.1.len()).max_by_key(|&i| self.1[i].1.size()).expect("a branch");
            path.push((self.0, self.1[i].0, true));
            let mut tree = std::mem::replace(&mut self.1[i].1, Tree(1, vec![]));
            assert!(tree.0 != 1, "the limit is too small");
            for &(d, w, _) in path.iter().filter(|p| !p.2).collect::<Vec<_>>().into_iter().rev() {
                tree = Tree(d, vec![(w, tree)]);
            }
            let known: Vec<usize> = path.iter().filter(|p| p.2).map(|p| p.1).collect();
            path.pop();
            parts.push((known.clone(), tree, std::mem::replace(&mut cuts[i], vec![known])));
        }
        cuts.concat()
    }
}

/// Words that no table has together, a refutation, and the words of the parts that it uses.
type Part = (Vec<usize>, Tree, Vec<Vec<usize>>);

/// The same for some claims, on all cores.
fn certificates(p: &Problem, claims: &[Claim]) -> Vec<Vec<Tree>> {
    let starts: Vec<Vec<Vec<Word>>> = claims.iter().map(|c| starts(p.letters, c)).collect();
    let work: Vec<(usize, usize)> = starts.iter().enumerate().flat_map(|(i, s)| (0..s.len()).map(move |j| (i, j))).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done = std::sync::Mutex::new(vec![None; work.len()]);
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get()) {
            scope.spawn(|| loop {
                let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(&(i, j)) = work.get(k) else { return };
                let tree = certificate(p, &claims[i], &starts[i][j]);
                done.lock().unwrap()[k] = Some(tree);
            });
        }
    });
    let mut trees = done.into_inner().unwrap().into_iter().map(|t| t.expect("a certificate for each start"));
    starts.iter().map(|s| trees.by_ref().take(s.len()).collect()).collect()
}

/// A claim in Lean.
fn lean(c: &Claim, starts: usize, cuts: &[Vec<Word>]) -> String {
    let list = |l: &[Word]| format!("[{}]", l.iter().map(|w| format!("{w:?}")).collect::<Vec<_>>().join(", "));
    let mut parts = vec![format!("gone := {}", list(&c.gone))];
    let mut add = |name: &str, l: &[Word]| if !l.is_empty() { parts.push(format!("{name} := {}", list(l))) };
    add("known", &c.known);
    add("no", &c.no);
    add("more", &c.more);
    add("less", &c.less);
    if c.wide {
        parts.push("wide := true".into());
    }
    if !c.pick.is_empty() {
        let pick: Vec<String> = c.pick.iter().map(|(g, m)| format!("({g:?}, {m})")).collect();
        parts.push(format!("pick := [{}]", pick.join(", ")));
    }
    if !cuts.is_empty() {
        parts.push(format!("cuts := [{}]", cuts.iter().map(|l| list(l)).collect::<Vec<_>>().join(", ")));
    }
    if starts != 1 {
        parts.push(format!("certs := {starts}"));
    }
    // lines of at most 120 characters
    let mut lines = vec![String::from("  {")];
    for (i, part) in parts.iter().enumerate() {
        let part = format!(" {part}{}", if i + 1 < parts.len() { "," } else { " }" });
        for (j, piece) in part.split_inclusive("], ").enumerate() {
            if lines.last().unwrap().len() + piece.len() > 118 {
                lines.push(String::from("     "));
            }
            let piece = if j == 0 || !lines.last().unwrap().trim().is_empty() { piece } else { piece.trim_start() };
            lines.last_mut().unwrap().push_str(piece);
        }
    }
    lines.iter().map(|l| l.trim_end()).collect::<Vec<_>>().join("\n")
}

/// A theorem has about so many steps.
const STEPS: usize = 2600;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, file, theorems] = &args[..] else { panic!("the file with the claims, and how many theorems go in a module") };
    let text = std::fs::read_to_string(file).expect("a readable file");
    let theorems: usize = theorems.parse().expect("a number");
    let lines = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#'));
    let claims: Vec<Claim> = lines.map(parse).collect();
    let p = problem(6);
    let trees = certificates(&p, &claims);
    // the claims in Lean with their certificates, a 0 after each: first the parts that a long one is cut in
    let mut all: Vec<(String, Vec<usize>)> = vec![];
    for (c, mut starts) in claims.into_iter().zip(trees) {
        eprintln!("{:?} {:?} {:?}: {} steps", c.gone, c.known, c.no, starts.iter().map(Tree::size).sum::<usize>());
        let count = starts.len();
        let word = |l: &Vec<usize>| -> Vec<Word> { l.iter().map(|&w| p.words[w].clone()).collect() };
        let words = |l: Vec<Vec<usize>>| -> Vec<Vec<Word>> { l.iter().map(word).collect() };
        let mut cuts = vec![];
        if c.wide {
            let mut parts = vec![];
            cuts = words(starts[0].cut(&mut vec![], STEPS, &mut parts));
            for (known, tree, inner) in parts {
                let known = word(&known).into_iter().chain(c.known.iter().cloned()).collect();
                let mut code = vec![];
                tree.write(&mut code);
                code.push(0);
                // the words of its parts beyond its own
                let inner = words(inner);
                all.push((lean(&Claim { known, ..c.clone() }, 1, &inner), code));
            }
        }
        let mut code = vec![];
        for t in &starts {
            t.write(&mut code);
            code.push(0);
        }
        all.push((lean(&c, count, &cuts), code));
    }
    let mut groups: Vec<(Vec<String>, Vec<usize>)> = vec![];
    for (claim, code) in all {
        if groups.last().is_none_or(|g| g.1.len() + code.len() > STEPS) {
            groups.push((vec![], vec![]));
        }
        let g = groups.last_mut().unwrap();
        g.0.push(claim);
        g.1.extend(code);
    }
    eprintln!("{} theorems, {} numbers", groups.len(), groups.iter().map(|g| g.1.len()).sum::<usize>());
    // the first part of the output is for the module with the claims, and each other part for one with certificates
    for (i, g) in groups.iter().enumerate() {
        println!("def claims{i} : List Proof := [\n{}]\n", g.0.join(",\n"));
        println!("def before{} : List Claim := claims{i}.map (·.toClaim) ++ before{i}\n", i + 1);
    }
    for (i, g) in groups.iter().enumerate() {
        if i % theorems == 0 {
            println!("-- module {}\n", i / theorems + 1);
        }
        let line = |row: &[usize]| format!("  0x1{}", row.iter().map(|n| format!("{n:03x}")).collect::<String>());
        println!("def certs{i} : List Nat := read 12 [\n{}]\n", g.1.chunks(36).map(line).collect::<Vec<_>>().join(",\n"));
        println!("theorem proved{i} : proved S₆ (S₆.masks 11) (S₆.rows 11) 6 before{i} claims{i} (cut certs{i} []) = true := by");
        println!("  decide +kernel\n");
    }
}
