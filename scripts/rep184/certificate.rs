// Step REP184: certificates for the searches of Cleap/Bridge/REP184Forced.lean.
//
//     rustc -O -o /tmp/certificate scripts/rep184/certificate.rs
//     /tmp/certificate SHORT FILL < KNOWN
//
// Tables for the fields 0 to 5 with the tails KNOWN (one a line, the empty one is an empty line), and one tail more for each demand of
// the word SHORT. The demand of SHORT for the letter FILL gets its two tails at the start, in all ways. Its other demands are left open.
// Each line of the answer is the certificate of one start: the numbers of the demands that are looked at, and 1 for a table that is found.
// The table comes after them, on a line that begins with a full stop. Nothing relies on this program: Lean checks what it writes.
//
// The search looks at a demand with the fewest servers. If each has two or more, it tries each of these demands and follows what is
// forced, and takes the one after which most is known.
use std::collections::{BTreeSet, HashMap};
use std::io::Read;

const N: usize = 1957;
type Word = Vec<u8>;

fn without(m: u8, w: &[u8]) -> Word {
    w.iter().copied().filter(|&x| x != m).collect()
}

fn words(w: &mut Word, all: &mut Vec<Word>) {
    all.push(w.clone());
    for x in b'0'..=b'5' {
        if !w.contains(&x) {
            w.push(x);
            words(w, all);
            w.pop();
        }
    }
}

struct Search {
    /// For each demand that is asked, by its number, the words that serve it. The number is that of the letter and the word.
    serves: Vec<Vec<usize>>,
    /// The demands of each word that are asked.
    demands: Vec<Vec<usize>>,
    order: Vec<usize>,
}

/// Which demands are served, which words can still be added, and how many of these each demand has.
#[derive(Clone)]
struct State {
    served: Vec<bool>,
    free: Vec<bool>,
    count: Vec<u8>,
    done: u32,
    /// Demands that got one server or none.
    few: Vec<usize>,
}

impl Search {
    fn add(&self, s: &mut State, w: usize) {
        for &d in &self.demands[w] {
            self.serve(s, d);
        }
    }

    fn serve(&self, s: &mut State, d: usize) {
        s.done += !s.served[d] as u32;
        s.served[d] = true;
        for &v in &self.serves[d] {
            if s.free[v] {
                s.free[v] = false;
                for &e in &self.demands[v] {
                    s.count[e] -= 1;
                    if s.count[e] < 2 {
                        s.few.push(e);
                    }
                }
            }
        }
    }

    fn with(&self, s: &State, w: usize) -> State {
        let mut s = s.clone();
        self.add(&mut s, w);
        s
    }

    fn left(&self, s: &State, d: usize) -> Vec<usize> {
        self.serves[d].iter().copied().filter(|&w| s.free[w]).collect()
    }

    /// A demand with one server or none, if there is one: none first.
    fn forced(&self, s: &mut State) -> Option<usize> {
        let served = &s.served;
        s.few.retain(|&d| !served[d]);
        let none = s.few.iter().copied().find(|&d| s.count[d] == 0);
        none.or(s.few.first().copied())
    }

    /// The demands with the fewest servers.
    fn fewest(&self, s: &State) -> Vec<usize> {
        let open = || self.order.iter().copied().filter(|&d| !s.served[d]);
        match open().map(|d| s.count[d]).min() {
            None => vec![],
            Some(n) => open().filter(|&d| s.count[d] == n).collect(),
        }
    }

    /// What is forced: how many demands are served in the end, or nothing if there is no table, and the steps it took.
    fn follow(&self, mut s: State) -> (Option<u32>, u32) {
        let mut steps = 0;
        while let Some(d) = self.forced(&mut s) {
            steps += 1;
            match self.left(&s, d).first() {
                None => return (None, steps),
                Some(&w) => self.add(&mut s, w),
            }
        }
        (Some(s.done), steps)
    }

    fn choose(&self, s: &mut State, base: f64) -> Option<usize> {
        if let Some(d) = self.forced(s) {
            return Some(d);
        }
        let ds = self.fewest(s);
        let cost = |d: usize| -> f64 {
            self.left(s, d)
                .into_iter()
                .map(|w| match self.follow(self.with(s, w)) {
                    (None, k) => k as f64,
                    (Some(c), k) => k as f64 + 2000.0 * base.powf(-((c - s.done) as f64)),
                })
                .sum()
        };
        ds.iter().map(|&d| (cost(d), d)).min_by(|a, b| a.partial_cmp(b).unwrap()).map(|x| x.1)
    }

    fn walk(&self, mut s: State, table: &mut Vec<usize>, out: &mut Vec<usize>, found: &mut BTreeSet<Vec<usize>>, base: f64) {
        match self.choose(&mut s, base) {
            None => {
                let mut t = table.clone();
                t.sort();
                found.insert(t);
                out.push(1);
            }
            Some(d) => {
                out.push(d);
                for w in self.left(&s, d) {
                    table.push(w);
                    self.walk(self.with(&s, w), table, out, found, base);
                    table.pop();
                }
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let short: Word = args[1].bytes().collect();
    let fill = args[2].as_bytes()[0];
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let mut all = vec![];
    words(&mut vec![], &mut all);
    assert_eq!(all.len(), N);
    let number: HashMap<Word, usize> = all.iter().cloned().enumerate().map(|(i, w)| (w, i)).collect();
    let code = |m: u8, w: &[u8]| {
        let mut u = vec![m];
        u.extend(without(m, w));
        number[&u]
    };
    let letters = b'0'..=b'5';
    let quiet: Vec<usize> = letters.clone().filter(|&m| m != fill).map(|m| code(m, &short)).collect();
    let mut s = Search { serves: vec![vec![]; N], demands: vec![], order: vec![] };
    for w in &all {
        s.demands.push(letters.clone().map(|m| code(m, w)).filter(|d| !quiet.contains(d)).collect());
        if !w.is_empty() && !quiet.contains(&number[w]) {
            s.order.push(number[w]);
        }
        if let Some((&m, u)) = w.split_first() {
            let put = |i: usize| [&u[..i], &[m], &u[i..]].concat();
            let every = std::iter::once(u.to_vec()).chain((0..=u.len()).map(put));
            s.serves[number[w]] = every.filter(|v| *v != short).map(|v| number[&v]).collect();
        }
    }
    s.order.sort_by_key(|&d| (all[d].len(), d));
    // the starts
    let known: BTreeSet<usize> = text.split('\n').map(|l| number[&l.bytes().collect::<Word>()]).collect();
    let target = code(fill, &short);
    let count = s.serves.iter().map(|l| l.len() as u8).collect();
    let mut open = State { served: vec![false; N], free: vec![true; N], count, done: 0, few: vec![] };
    let short = number[&short];
    open.free[short] = false; // it serves no demand here: `serves` doesn't have it
    for &w in &known {
        for &d in &s.demands[w] {
            assert!(d == target || !open.served[d]);
            if d != target {
                s.serve(&mut open, d);
            }
        }
    }
    let have: Vec<usize> = s.serves[target].iter().copied().filter(|w| known.contains(w)).collect();
    let servers = s.serves[target].clone();
    let mut found = BTreeSet::new();
    let mut total = 0;
    for (i, &v) in servers.iter().enumerate() {
        for &w in &servers[i + 1..] {
            // the two tails for this demand, those that are known among them
            let mut now = open.clone();
            let mut table: Vec<usize> = known.iter().copied().collect();
            let mut fits = have.iter().all(|h| *h == v || *h == w);
            for x in [v, w] {
                if !known.contains(&x) {
                    for &d in s.demands[x].iter().filter(|&&d| d != target) {
                        fits &= !now.served[d];
                        s.serve(&mut now, d);
                    }
                    table.push(x);
                }
            }
            if !fits {
                continue;
            }
            s.serve(&mut now, target);
            let best = [1.02, 1.05, 1.1, 1.2]
                .iter()
                .map(|&base| {
                    let (mut out, mut f) = (vec![], BTreeSet::new());
                    s.walk(now.clone(), &mut table.clone(), &mut out, &mut f, base);
                    (out, f)
                })
                .min_by_key(|x| x.0.len())
                .unwrap();
            total += best.0.len();
            println!("{}", best.0.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(" "));
            found.extend(best.1);
        }
    }
    for t in &found {
        println!(".{}", t.iter().map(|&i| format!("_{}", String::from_utf8(all[i].clone()).unwrap())).collect::<Vec<_>>().join(" "));
    }
    eprintln!("{total} steps, {} tables", found.len());
}
