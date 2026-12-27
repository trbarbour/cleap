// Step REP79: shorten a list of tails for seven fields by exact searches on small parts of it.
//
//     rustc -O --edition 2021 -o /tmp/local scripts/rep79/local.rs
//     python3 scripts/rep79/analysis.py --before > /tmp/before          the list of step REP63
//     python3 scripts/rep79/analysis.py --after > /tmp/after            the shorter list
//     /tmp/local near /tmp/before 3                                     all exchanges of up to 3 tails for fewer
//     /tmp/local parts /tmp/after 1 3000 40 120 5000                    seed, parts, sizes from and to, limit
//
// Nothing relies on this program: Lean and scripts/rep79/analysis.py check the list. The digits of a tail are the fields,
// 1 to 7, and 0 is the empty tail. The same arguments give the same result.
//
// A demand is a field `m` and a tail `u` without it. A tail serves it if it is `u` once `m` is taken out, so each tail serves
// seven demands. Each demand must be served, by one tail or more. A *part* is some tails of the list. All others are
// frozen. The demands that only the part serves have to be served again, and no other demand can lose a tail. A search
// tries to do so with one tail less. It looks for the demand with the fewest tails that can serve it and tries each of
// these. With `k` tails for `n` demands `7 k - n` services are left over, so a branch ends once more than that are wasted.
// So a search that ends without a result, before the limit on its nodes, shows that this part can't be shorter while the
// others stay. This says nothing about the whole list.
//
// `near` goes through every part of at most the given size that could be shorter, without a limit. `parts` takes larger
// parts at random. It replaces a part by another choice of the same size, if one is found quickly, so that the next differ.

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
    demands: Vec<[usize; 7]>, // for each tail the demands that it serves
    serve: Vec<Vec<usize>>,   // for each demand the tails that serve it
}

fn problem() -> Problem {
    let mut words: Vec<Word> = vec![vec![]];
    let mut next = 0;
    while next < words.len() {
        for c in (0..7).filter(|c| !words[next].contains(c)).collect::<Vec<u8>>() {
            let mut longer = words[next].clone();
            longer.push(c);
            words.push(longer);
        }
        next += 1;
    }
    let mut number: HashMap<(u8, Word), usize> = HashMap::new();
    let (mut demands, mut serve) = (vec![], vec![]);
    for (k, w) in words.iter().enumerate() {
        demands.push(std::array::from_fn(|m| {
            let m = m as u8;
            let rest = w.iter().copied().filter(|&c| c != m).collect();
            let fresh = number.len();
            let d = *number.entry((m, rest)).or_insert(fresh);
            if d == fresh {
                serve.push(vec![]);
            }
            serve[d].push(k);
            d
        }));
    }
    Problem { words, demands, serve }
}

/// Some tails, and how many of them serve each demand.
struct List<'a> {
    p: &'a Problem,
    tails: Vec<usize>,
    there: Vec<bool>,
    times: Vec<usize>,
}

impl List<'_> {
    fn put(&mut self, w: usize) {
        assert!(!self.there[w], "a tail twice");
        self.there[w] = true;
        self.tails.push(w);
        self.p.demands[w].iter().for_each(|&d| self.times[d] += 1);
    }

    fn take_out(&mut self, w: usize) {
        assert!(self.there[w]);
        self.there[w] = false;
        self.tails.swap_remove(self.tails.iter().rposition(|&v| v == w).unwrap());
        self.p.demands[w].iter().for_each(|&d| self.times[d] -= 1);
    }

    fn complete(&self) -> bool {
        self.times.iter().all(|&n| n > 0)
    }

    /// How many of the demands of a tail are served already.
    fn wasted(&self, w: usize) -> usize {
        self.p.demands[w].iter().filter(|&&d| self.times[d] > 0).count()
    }
}

#[derive(PartialEq)]
enum End {
    Found,
    None,
    Limit,
}

struct Search {
    open: Vec<usize>,     // the demands that only the part served
    banned: Vec<bool>,    // tails that were tried before in a branch above
    nodes: usize,
    limit: usize,
}

impl Search {
    /// Serve the open demands with at most `waste` services left over. The tails are added to the list.
    fn run(&mut self, list: &mut List, random: &mut Random, waste: usize) -> End {
        self.nodes += 1;
        if self.nodes > self.limit {
            return End::Limit;
        }
        let mut best: Option<Vec<(usize, usize)>> = None;
        let first = random.below(self.open.len());
        for i in 0..self.open.len() {
            let d = self.open[(first + i) % self.open.len()];
            if list.times[d] > 0 {
                continue;
            }
            let tails = list.p.serve[d].iter().filter(|&&w| !self.banned[w]);
            let row: Vec<_> = tails.map(|&w| (list.wasted(w), w)).filter(|&(n, _)| n <= waste).collect();
            if best.as_ref().is_none_or(|b| row.len() < b.len()) {
                best = Some(row);
            }
            if best.as_ref().unwrap().len() <= 1 {
                break;
            }
        }
        let Some(mut row) = best else { return End::Found };
        for i in (1..row.len()).rev() {
            row.swap(i, random.below(i + 1));
        }
        row.sort_by_key(|&(n, _)| n);
        let mut tried = vec![];
        let mut end = End::None;
        for (n, w) in row {
            list.put(w);
            end = self.run(list, random, waste - n);
            if end == End::Found {
                break;
            }
            list.take_out(w);
            if end == End::Limit {
                break;
            }
            self.banned[w] = true;
            tried.push(w);
        }
        tried.iter().for_each(|&w| self.banned[w] = false);
        end
    }
}

/// Some tails of the list that lie close together, from a demand that is served twice.
fn part(list: &List, random: &mut Random, size: usize) -> Vec<usize> {
    let p = list.p;
    let start = loop {
        let d = p.demands[list.tails[random.below(list.tails.len())]][random.below(7)];
        if list.times[d] > 1 {
            break d;
        }
    };
    let mut part: Vec<usize> = p.serve[start].iter().copied().filter(|&w| list.there[w]).collect();
    while part.len() < size {
        // A tail that isn't there and shares a demand with the part, and the tails that share one with it.
        let row = &p.serve[p.demands[part[random.below(part.len())]][random.below(7)]];
        let new = row[random.below(row.len())];
        let mut near: Vec<usize> = p.demands[new].iter().flat_map(|&d| p.serve[d].iter().copied()).collect();
        near.retain(|w| list.there[*w] && !part.contains(w));
        near.sort();
        near.dedup();
        if near.is_empty() {
            continue;
        }
        if random.below(3) > 0 {
            let shared = |w: usize| p.demands[w].iter().filter(|&&d| list.times[d] > 1).count();
            let most = near.iter().map(|&w| shared(w)).max().unwrap();
            near.retain(|&w| shared(w) == most);
        }
        part.push(near[random.below(near.len())]);
    }
    part
}

fn read<'a>(p: &'a Problem, text: &str) -> List<'a> {
    let index: HashMap<&Word, usize> = p.words.iter().enumerate().map(|(i, w)| (w, i)).collect();
    let mut list = List { p, tails: vec![], there: vec![false; p.words.len()], times: vec![0; p.serve.len()] };
    for t in text.split_whitespace() {
        let w: Word = if t == "0" { vec![] } else { t.bytes().map(|b| b.wrapping_sub(b'1')).collect() };
        list.put(*index.get(&w).unwrap_or_else(|| panic!("{t} isn't a tail: a field twice or another digit")));
    }
    assert!(list.complete(), "the list leaves a demand open");
    list
}

/// The demands that only `old` served, once it is taken out of the list.
fn open_demands(list: &List, old: &[usize]) -> Vec<usize> {
    let mut open: Vec<usize> = old.iter().flat_map(|&w| list.p.demands[w]).filter(|&d| list.times[d] == 0).collect();
    open.sort();
    open.dedup();
    open
}

/// All parts of at most `size` tails that could be shorter.
///
/// Take a part that can be exchanged for fewer tails, with no smaller one inside it. Then its tails are connected, if two
/// are linked when one new tail serves a demand of each: otherwise one of the pieces alone could be exchanged for fewer.
/// And its services for demands that it needn't serve, `spare` for each tail at most, are seven or more. So it is enough
/// to go through the connected parts with this sum. Each is built from its first tail, in the order from the largest
/// `spare`, so no other has more than the first.
struct Near<'a, 'b> {
    list: &'b mut List<'a>,
    random: Random,
    spare: Vec<usize>,
    links: Vec<Vec<usize>>, // the places of the linked tails that come later
    order: Vec<usize>,
    seen: Vec<bool>,
    size: usize,
    tested: usize,
    found: Vec<(Vec<usize>, Vec<usize>)>,
}

impl Near<'_, '_> {
    fn go(&mut self, part: &mut Vec<usize>, next: Vec<usize>, sum: usize) {
        if sum >= 7 {
            self.test(part);
        }
        if part.len() == self.size {
            return;
        }
        let left = (self.size - part.len() - 1) * self.spare[self.order[part[0]]];
        // Each connected part comes up once: a tail that was passed over isn't taken later in the same branch.
        for i in 0..next.len() {
            let v = next[i];
            let sum = sum + self.spare[self.order[v]];
            if sum + left < 7 {
                continue;
            }
            let mut later = next[i + 1..].to_vec();
            let fresh: Vec<usize> = self.links[v].iter().copied().filter(|&u| u > part[0] && !self.seen[u]).collect();
            fresh.iter().for_each(|&u| self.seen[u] = true);
            later.extend(&fresh);
            part.push(v);
            self.go(part, later, sum);
            part.pop();
            fresh.iter().for_each(|&u| self.seen[u] = false);
        }
    }

    fn test(&mut self, part: &[usize]) {
        let old: Vec<usize> = part.iter().map(|&i| self.order[i]).collect();
        old.iter().for_each(|&w| self.list.take_out(w));
        let open = open_demands(self.list, &old);
        let kept = self.list.tails.len();
        if open.len() + 7 <= 7 * old.len() {
            self.tested += 1;
            let waste = 7 * (old.len() - 1) - open.len();
            let mut search = Search { open, banned: vec![false; self.list.p.words.len()], nodes: 0, limit: usize::MAX };
            if search.run(self.list, &mut self.random, waste) == End::Found {
                let new = self.list.tails[kept..].to_vec();
                new.iter().for_each(|&w| self.list.take_out(w));
                self.found.push((old.clone(), new));
            }
        }
        old.iter().for_each(|&w| self.list.put(w));
    }
}

fn near(list: &mut List, size: usize) {
    let p = list.p;
    let mut spare = vec![0; p.words.len()];
    for &w in &list.tails {
        spare[w] = p.demands[w].iter().filter(|&&d| list.times[d] > 1).count();
    }
    let mut order = list.tails.clone();
    order.sort_by_key(|&w| (std::cmp::Reverse(spare[w]), w));
    let place: HashMap<usize, usize> = order.iter().enumerate().map(|(i, &w)| (w, i)).collect();
    let around = |w: usize| p.demands[w].iter().flat_map(|&d| p.serve[d].iter().copied());
    let links = order.iter().map(|&w| {
        let set: HashSet<usize> = around(w).flat_map(around).filter_map(|v| place.get(&v).copied()).collect();
        let mut row: Vec<usize> = set.into_iter().filter(|&i| i != place[&w]).collect();
        row.sort();
        row
    });
    let links: Vec<Vec<usize>> = links.collect();
    let seen = vec![false; order.len()];
    let mut all = Near { list, random: Random(1), spare, links, order, seen, size, tested: 0, found: vec![] };
    for root in 0..all.order.len() {
        let next: Vec<usize> = all.links[root].iter().copied().filter(|&u| u > root).collect();
        all.seen[root] = true;
        next.iter().for_each(|&u| all.seen[u] = true);
        all.go(&mut vec![root], next, all.spare[all.order[root]]);
        all.seen.fill(false);
    }
    let inside = |a: &[usize], b: &[usize]| a.len() < b.len() && a.iter().all(|w| b.contains(w));
    all.found = all.found.iter().filter(|(b, _)| !all.found.iter().any(|(a, _)| inside(a, b))).cloned().collect();
    for (old, new) in &all.found {
        println!("{} -> {}", digits(p, old), digits(p, new));
    }
    let counts = (all.order.len(), all.tested, all.found.len());
    println!("{} tails; parts of at most {size}: {} searched, {} can be shorter with nothing shorter inside", counts.0, counts.1, counts.2);
}

fn digits(p: &Problem, tails: &[usize]) -> String {
    let one = |w: &Word| if w.is_empty() { "0".into() } else { w.iter().map(|c| (b'1' + c) as char).collect::<String>() };
    tails.iter().map(|&w| one(&p.words[w])).collect::<Vec<_>>().join(" ")
}

fn parts(list: &mut List, [seed, parts, from, to, limit]: [usize; 5]) {
    let p = list.p;
    let mut random = Random(seed as u64 * 7919 + 88172645463325252);
    let (mut settled, mut stopped, mut moved) = (0, 0, 0);
    for n in 0..parts {
        let size = from + random.below(to - from + 1);
        let old = part(list, &mut random, size);
        old.iter().for_each(|&w| list.take_out(w));
        let open = open_demands(list, &old);
        let left_over = 7 * old.len() - open.len();
        let mut search = Search { open, banned: vec![false; p.words.len()], nodes: 0, limit };
        let end = if left_over < 7 { End::None } else { search.run(list, &mut random, left_over - 7) };
        match end {
            End::Found => eprintln!("part {n}: {} tails", list.tails.len()),
            End::None => settled += 1,
            End::Limit => stopped += 1,
        }
        if end != End::Found {
            (search.nodes, search.limit) = (0, limit / 4);
            if search.run(list, &mut random, left_over) == End::Found {
                moved += 1;
            } else {
                old.iter().for_each(|&w| list.put(w));
            }
        }
        assert!(list.complete(), "a frozen demand was lost");
    }
    eprintln!("{} tails; {settled} parts can't be shorter, {stopped} not decided, {moved} exchanged", list.tails.len());
    list.tails.sort();
    println!("{}", digits(p, &list.tails));
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let numbers: Vec<usize> = args.iter().skip(2).map(|a| a.parse().expect("a number")).collect();
    let p = problem();
    let mut list = read(&p, &std::fs::read_to_string(args.get(1).expect("a file")).unwrap());
    match (args[0].as_str(), numbers.as_slice()) {
        ("near", &[size]) => near(&mut list, size),
        ("parts", &[a, b, c, d, e]) => parts(&mut list, [a, b, c, d, e]),
        _ => panic!("near FILE SIZE, or parts FILE SEED PARTS FROM TO LIMIT"),
    }
}
