// Step REP153: the search of step REP142 (scripts/rep142/frozen.rs), with a budget in steps and with starts that may be released.
//
//     rustc -O --edition 2021 -o /tmp/starts scripts/rep153/starts.rs
//     /tmp/starts fixed 1 200000 START > /tmp/list             seed, steps, start: the tails of the start always stay
//     /tmp/starts released 1 200000 START > /tmp/list          they are only the first tails, and nothing is forbidden
//     /tmp/starts half 1 200000 START > /tmp/list              fixed for the first half of the steps, then released
//
// START is a file with two lines. The first has the *parts*: words of fields, from 1. If the start is fixed, a tail that has no
// field of some part is inside, and only the tails of the second line may be there. A *step* takes one tail out, puts up to
// three in, and first shortens a list without an open demand. So the same arguments always give the same list, whatever else
// runs on the computer. The standard error has the step in which the length was found.
//
// Nothing relies on this program: scripts/rep153/check.py and Lean check the lists.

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

struct Problem {
    words: Vec<Word>,
    serves: Vec<Vec<usize>>, // the demands that a tail serves
    by: Vec<Vec<usize>>,     // the other way round, only with tails that may be there
}

fn problem(fields: u8, allowed: impl Fn(&[u8]) -> bool) -> Problem {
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
    let mut demand: HashMap<(u8, Word), usize> = HashMap::new();
    for w in &words {
        for m in (0..fields).filter(|m| !w.contains(m)) {
            let fresh = demand.len();
            demand.insert((m, w.clone()), fresh);
        }
    }
    let without = |m: u8, w: &Word| w.iter().copied().filter(|&x| x != m).collect::<Word>();
    let serves: Vec<Vec<usize>> = words.iter().map(|w| (0..fields).map(|m| demand[&(m, without(m, w))]).collect()).collect();
    let mut by = vec![vec![]; demand.len()];
    for (s, row) in serves.iter().enumerate().filter(|&(s, _)| allowed(&words[s])) {
        row.iter().for_each(|&d| by[d].push(s));
    }
    Problem { words, serves, by }
}

struct Search<'a> {
    p: &'a Problem,
    frozen: Vec<bool>,
    weight: Vec<i64>,    // of each demand
    served: Vec<u32>,    // how often each demand is served
    chosen: Vec<bool>,
    score: Vec<i64>,     // the weight won by a change of the tail: put it in, or take it out
    changed: Vec<u64>,   // the step of the last change
    allowed: Vec<bool>,  // no tail comes back before something next to it has changed
    open: Vec<usize>,
    open_at: Vec<usize>,
    list: Vec<usize>,
    list_at: Vec<usize>,
    size: i64,
}

impl<'a> Search<'a> {
    fn new(p: &'a Problem, frozen: Vec<bool>) -> Self {
        let (n, d) = (p.words.len(), p.by.len());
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

    fn put(&mut self, s: usize) {
        let p = self.p;
        self.chosen[s] = true;
        self.size += 1;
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
        self.size -= 1;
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

    /// Whether `s` is the better change: more weight, or as much and unchanged for longer.
    fn better(&self, s: usize, best: Option<usize>) -> bool {
        best.is_none_or(|t| {
            let (a, b) = (self.score[s], self.score[t]);
            a > b || (a == b && self.changed[s] < self.changed[t])
        })
    }

    fn first(&mut self, random: &mut Random) {
        while !self.open.is_empty() {
            let d = self.open[random.below(self.open.len())];
            let (mut best, mut ties) = (self.p.by[d][0], 1);
            for &s in &self.p.by[d][1..] {
                let (a, b) = (self.score[s], self.score[best]);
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

    fn run(&mut self, random: &mut Random, steps: u64, start: &[usize]) -> (Vec<usize>, u64) {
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
        let mut best = (i64::MAX, vec![], 0);
        for step in 1..=steps {
            while self.open.is_empty() {
                if self.size < best.0 {
                    best = (self.size, self.list.clone(), step);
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
                let Some(s) = new.filter(|_| self.size + 1 < best.0) else { break };
                self.put(s);
                self.changed[s] = step;
                for i in 0..self.open.len() {
                    let d = self.open[i];
                    self.weight[d] += 1;
                    self.p.by[d].iter().for_each(|&t| self.score[t] += 1);
                }
            }
        }
        (best.1, best.2)
    }
}

/// The digits are the fields, from 1.
fn number(w: &[u8]) -> u64 {
    w.iter().fold(0, |n, &x| 10 * n + u64::from(x) + 1)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    assert!(args.len() == 5, "fixed or released, seed, steps, a start");
    let steps: u64 = args[3].parse().expect("a number of steps");
    let stages: &[(bool, u64)] = match args[1].as_str() {
        "fixed" => &[(true, steps)],
        "released" => &[(false, steps)],
        "half" => &[(true, steps / 2), (false, steps - steps / 2)],
        other => panic!("{other} is neither fixed, released nor half"),
    };
    let text = std::fs::read_to_string(&args[4]).expect("a start");
    let mut lines = text.lines();
    let mut read = || lines.next().unwrap_or("").split_whitespace().map(String::from).collect::<Vec<_>>();
    let parts: Vec<Word> = read().iter().map(|t| t.bytes().map(|b| b - b'1').collect()).collect();
    let mut start: HashSet<u64> = read().iter().map(|t| t.parse().expect("a tail")).collect();
    start.insert(0);
    let mut random = Random(args[2].parse::<u64>().expect("a seed").wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut numbers: Vec<u64> = start.iter().copied().collect();
    numbers.sort_unstable();
    let (mut done, mut found) = (0, 0);
    for &(fixed, steps) in stages {
        let p = problem(7, |w| {
            !fixed || start.contains(&number(w)) || !parts.iter().any(|part| part.iter().all(|x| !w.contains(x)))
        });
        let first: Vec<usize> = (0..p.words.len()).filter(|&s| numbers.binary_search(&number(&p.words[s])).is_ok()).collect();
        assert!(first.len() == numbers.len(), "a word of the start isn't a tail");
        // The empty tail always stays.
        let frozen: Vec<bool> = p.words.iter().map(|w| if fixed { start.contains(&number(w)) } else { w.is_empty() }).collect();
        let (list, step) = Search::new(&p, frozen).run(&mut random, steps, &first);
        if found == 0 || list.len() < numbers.len() {
            found = done + step;
        }
        done += steps;
        numbers = list.iter().map(|&s| number(&p.words[s])).collect();
        numbers.sort_unstable();
    }
    println!("{}", numbers.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    eprintln!("{found}");
}
