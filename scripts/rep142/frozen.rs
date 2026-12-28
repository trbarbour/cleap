// Step REP142: the search of step REP90 (scripts/rep90/groups.rs) for lists that have some given tails.
//
//     rustc -O --edition 2021 -o /tmp/frozen scripts/rep142/frozen.rs
//     /tmp/frozen 0123456 1 60 START > /tmp/list               renamings, seed, seconds, start
//     /tmp/frozen 0123456 1 60 START /tmp/list                 the same from a list that is there
//
// START is a file with two lines. The first has the *parts*: words of fields, from 1. A tail that has no field of some part
// is inside, and only the tails of the second line may be there. These always stay. An empty first line forbids nothing.
//
// Nothing relies on this program: scripts/rep142/check.py and Lean check the list. Only the frozen tails are new here. The
// search stops after so many seconds of the clock, so the same arguments can give another list on another computer.

use std::collections::{HashMap, HashSet};

type Word = Vec<u8>;

struct Random(u64);

impl Random {
    fn below(&mut self, k: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % k as u64) as usize
    }
}

struct Symmetry {
    names: Vec<u8>,
    back: bool,
}

impl Symmetry {
    fn turn(&self, w: &[u8]) -> Word {
        let mut v: Word = w.iter().map(|&x| self.names[x as usize]).collect();
        if self.back {
            v.reverse();
        }
        v
    }
}

struct Problem {
    words: Vec<Word>,
    classes: Vec<Vec<usize>>, // the tails of each class
    serves: Vec<Vec<usize>>,  // the classes of demands that a class of tails serves
    by: Vec<Vec<usize>>,      // the other way round
}

fn problem(fields: u8, symmetries: &[Symmetry], allowed: impl Fn(&[u8]) -> bool) -> Problem {
    let mut words: Vec<Word> = vec![vec![]];
    let mut next = 0;
    while next < words.len() {
        for c in (0..fields).filter(|c| !words[next].contains(c)).collect::<Vec<_>>() {
            let mut longer = words[next].clone();
            longer.push(c);
            words.push(longer);
        }
        next += 1;
    }
    let index: HashMap<Word, usize> = words.iter().cloned().enumerate().map(|(i, w)| (w, i)).collect();
    let mut class_of = vec![None; words.len()];
    let mut classes: Vec<Vec<usize>> = vec![];
    for i in 0..words.len() {
        let (mut class, mut todo) = (vec![], vec![i]);
        while let Some(j) = todo.pop() {
            if class_of[j].is_none() {
                class_of[j] = Some(classes.len());
                class.push(j);
                todo.extend(symmetries.iter().map(|s| index[&s.turn(&words[j])]));
            }
        }
        if !class.is_empty() {
            classes.push(class);
        }
    }
    let mut demand: HashMap<(u8, Word), usize> = HashMap::new();
    let mut demands = 0;
    for w in &words {
        for m in (0..fields).filter(|m| !w.contains(m)) {
            if demand.contains_key(&(m, w.clone())) {
                continue;
            }
            let mut todo = vec![(m, w.clone())];
            while let Some(key) = todo.pop() {
                if !demand.contains_key(&key) {
                    todo.extend(symmetries.iter().map(|s| (s.names[key.0 as usize], s.turn(&key.1))));
                    demand.insert(key, demands);
                }
            }
            demands += 1;
        }
    }
    let serves: Vec<Vec<usize>> = classes
        .iter()
        .map(|class| {
            let w = &words[class[0]];
            let without = |m: u8| w.iter().copied().filter(|&x| x != m).collect::<Word>();
            let mut row: Vec<usize> = (0..fields).map(|m| demand[&(m, without(m))]).collect();
            row.sort_unstable();
            row.dedup();
            row
        })
        .collect();
    let mut by = vec![vec![]; demands];
    for (s, row) in serves.iter().enumerate() {
        if !allowed(&words[classes[s][0]]) {
            continue;
        }
        row.iter().for_each(|&d| by[d].push(s));
    }
    Problem { words, classes, serves, by }
}

struct Search<'a> {
    p: &'a Problem,
    frozen: Vec<bool>,
    weight: Vec<i64>,    // of each demand
    served: Vec<u32>,    // how often each demand is served
    chosen: Vec<bool>,
    score: Vec<i64>,     // the weight won by a change of the class: put it in, or take it out
    changed: Vec<u64>,   // the step of the last change
    allowed: Vec<bool>,  // no class comes back before something next to it has changed
    open: Vec<usize>,
    open_at: Vec<usize>,
    list: Vec<usize>,
    list_at: Vec<usize>,
    size: i64,
}

impl<'a> Search<'a> {
    fn new(p: &'a Problem, frozen: Vec<bool>) -> Self {
        let (n, d) = (p.classes.len(), p.by.len());
        Search {
            p,
            frozen,
            weight: vec![1; d],
            served: vec![0; d],
            chosen: vec![false; n],
            score: p.serves.iter().map(|row| row.len() as i64).collect(),
            changed: vec![0; n],
            allowed: vec![true; n],
            open: (0..d).collect(),
            open_at: (0..d).collect(),
            list: vec![],
            list_at: vec![0; n],
            size: 0,
        }
    }

    fn cost(&self, s: usize) -> i64 {
        self.p.classes[s].len() as i64
    }

    fn put(&mut self, s: usize) {
        let p = self.p;
        self.chosen[s] = true;
        self.size += self.cost(s);
        self.score[s] = -self.score[s];
        self.list_at[s] = self.list.len();
        self.list.push(s);
        for &d in &p.serves[s] {
            self.served[d] += 1;
            if self.served[d] == 1 {
                let last = self.open.pop().expect("this one is open");
                if last != d {
                    self.open[self.open_at[d]] = last;
                    self.open_at[last] = self.open_at[d];
                }
                p.by[d].iter().filter(|&&t| t != s).for_each(|&t| self.score[t] -= self.weight[d]);
            } else if self.served[d] == 2 {
                for &t in p.by[d].iter().filter(|&&t| t != s) {
                    self.score[t] += if self.chosen[t] { self.weight[d] } else { 0 };
                }
            }
            p.by[d].iter().for_each(|&t| self.allowed[t] = true);
        }
    }

    fn take(&mut self, s: usize) {
        let p = self.p;
        self.chosen[s] = false;
        self.size -= self.cost(s);
        self.score[s] = -self.score[s];
        let last = self.list.pop().expect("this one is in the list");
        if last != s {
            self.list[self.list_at[s]] = last;
            self.list_at[last] = self.list_at[s];
        }
        for &d in &p.serves[s] {
            self.served[d] -= 1;
            if self.served[d] == 0 {
                self.open_at[d] = self.open.len();
                self.open.push(d);
                p.by[d].iter().filter(|&&t| t != s).for_each(|&t| self.score[t] += self.weight[d]);
            } else if self.served[d] == 1 {
                for &t in &p.by[d] {
                    self.score[t] -= if self.chosen[t] { self.weight[d] } else { 0 };
                }
            }
            p.by[d].iter().for_each(|&t| self.allowed[t] = true);
        }
        self.allowed[s] = false;
    }

    /// Whether `s` is the better change: more weight for each tail, or as much and unchanged for longer.
    fn better(&self, s: usize, best: Option<usize>) -> bool {
        best.is_none_or(|t| {
            let (a, b) = (self.score[s] * self.cost(t), self.score[t] * self.cost(s));
            a > b || (a == b && self.changed[s] < self.changed[t])
        })
    }

    fn first(&mut self, random: &mut Random) {
        while !self.open.is_empty() {
            let d = self.open[random.below(self.open.len())];
            let (mut best, mut ties) = (self.p.by[d][0], 1);
            for &s in &self.p.by[d][1..] {
                let (a, b) = (self.score[s] * self.cost(best), self.score[best] * self.cost(s));
                if a > b {
                    (best, ties) = (s, 1);
                } else if a == b {
                    ties += 1;
                    if random.below(ties) == 0 {
                        best = s;
                    }
                }
            }
            self.put(best);
        }
    }

    fn run(&mut self, random: &mut Random, seconds: u64, start: &[usize]) -> Vec<usize> {
        for s in 0..self.frozen.len() {
            if self.frozen[s] {
                self.put(s);
            }
        }
        for &s in start {
            if !self.chosen[s] {
                self.put(s);
            }
        }
        self.first(random);
        let mut best = (i64::MAX, vec![]);
        let begin = std::time::Instant::now();
        for step in 1.. {
            if step % 1024 == 0 && begin.elapsed().as_secs() >= seconds {
                break;
            }
            while self.open.is_empty() {
                if self.size < best.0 {
                    best = (self.size, self.list.clone());
                    eprintln!("{} tails after {step} steps", self.size);
                }
                let mut out = None;
                for &s in &self.list {
                    if !self.frozen[s] && self.better(s, out) {
                        out = Some(s);
                    }
                }
                let s = out.expect("more than the frozen tails");
                self.take(s);
                self.changed[s] = step;
            }
            let mut out = None;
            for _ in 0..60 {
                let s = self.list[random.below(self.list.len())];
                if !self.frozen[s] && (self.changed[s] + 3 <= step || step <= 3) && self.better(s, out) {
                    out = Some(s);
                }
            }
            let Some(s) = out else { continue };
            self.take(s);
            self.changed[s] = step;
            for _ in 0..3 {
                if self.open.is_empty() {
                    break;
                }
                let d = self.open[random.below(self.open.len())];
                let mut new = None;
                for &s in &self.p.by[d] {
                    if !self.chosen[s] && self.allowed[s] && self.better(s, new) {
                        new = Some(s);
                    }
                }
                let Some(s) = new.filter(|&s| self.size + self.cost(s) < best.0) else { break };
                self.put(s);
                self.changed[s] = step;
                for i in 0..self.open.len() {
                    let d = self.open[i];
                    self.weight[d] += 1;
                    self.p.by[d].iter().for_each(|&t| self.score[t] += 1);
                }
            }
        }
        best.1
    }
}

/// The digits are the fields, from 1.
fn number(w: &[u8]) -> u64 {
    w.iter().fold(0, |n, &x| 10 * n + u64::from(x) + 1)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    assert!((5..=6).contains(&args.len()), "renamings, seed, seconds, a start, and a file with a list if there is one");
    const FIELDS: u8 = 7;
    let symmetries: Vec<Symmetry> = args[1]
        .split(',')
        .map(|text| {
            let names: Vec<u8> = text.trim_end_matches('r').bytes().map(|b| b - b'0').collect();
            let mut sorted = names.clone();
            sorted.sort_unstable();
            assert!(sorted == (0..FIELDS).collect::<Vec<_>>(), "one name for each field");
            Symmetry { names, back: text.ends_with('r') }
        })
        .collect();
    let start = std::fs::read_to_string(&args[4]).expect("a start");
    let mut lines = start.lines();
    let mut read = || lines.next().unwrap_or("").split_whitespace().map(String::from).collect::<Vec<_>>();
    let parts: Vec<Word> = read().iter().map(|t| t.bytes().map(|b| b - b'1').collect()).collect();
    let mut kept: HashSet<u64> = read().iter().map(|t| t.parse().expect("a tail")).collect();
    kept.insert(0); // the empty tail always stays
    let p = problem(FIELDS, &symmetries, |w| {
        kept.contains(&number(w)) || !parts.iter().any(|part| part.iter().all(|x| !w.contains(x)))
    });
    let mut random = Random(args[2].parse::<u64>().expect("a seed").wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let frozen: Vec<bool> = p.classes.iter().map(|class| kept.contains(&number(&p.words[class[0]]))).collect();
    for (class, &f) in p.classes.iter().zip(&frozen) {
        assert!(class.iter().all(|&i| kept.contains(&number(&p.words[i])) == f), "the start has the symmetry");
    }
    let mut class_of: HashMap<u64, usize> = HashMap::new();
    for (s, class) in p.classes.iter().enumerate() {
        class_of.extend(class.iter().map(|&i| (number(&p.words[i]), s)));
    }
    let list: Vec<usize> = args.get(5).map_or(vec![], |file| {
        let text = std::fs::read_to_string(file).expect("a file");
        text.split_whitespace().map(|n| class_of[&n.parse().expect("a number")]).collect()
    });
    let list = Search::new(&p, frozen).run(&mut random, args[3].parse().expect("a number of seconds"), &list);
    let mut numbers: Vec<u64> = list.iter().flat_map(|&s| p.classes[s].iter().map(|&i| number(&p.words[i]))).collect();
    numbers.sort_unstable();
    println!("{}", numbers.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
}
