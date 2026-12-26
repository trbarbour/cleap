//! REP33: is there a pair of pieces that REP29's 23 tests miss?
//!
//! An exhaustive search over small programs, independent of the Lean development and of REPORT-REP29's argument on
//! paper. It assumes nothing about averages of coins. The semantics is the reading of demands: a run is a word of
//! alternatives, and a client's order gives a finite tree of words with the values at the leaves.
//!
//! * An environment has `coins` shared coins. A field is a decision tree over them that asks for a coin at most once on
//!   a path, so its demands can depend on what it reads, and fields share coins.
//! * A piece is a decision tree: a result, a coin of its own, or a field, with a branch for each answer.
//! * All coins have one place, so a client sees the order of the alternatives and not whose they are. With `places` in
//!   front of the other arguments, each coin of the environment has a place of its own.
//!
//! Two pieces with the same tree for every order from every state of the environment can replace each other anywhere,
//! so one of them is kept (`Level::grow`). Trees are compared by a 64-bit hash. A hash can only err by a collision; a
//! hit is checked again by direct simulation (`see`).
//!
//!     rustc --edition 2021 -O scripts/rep33/separate.rs -o /tmp/separate
//!     /tmp/separate help

use std::collections::{HashMap, HashSet};
use std::env;
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
use std::thread;

// ---------------------------------------------------------------- hashes

fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The hash of a tree that waits at a place, with these two subtrees.
fn wait(place: u8, a: u64, b: u64) -> u64 {
    node(a ^ if place == 0 { 0 } else { salt(place as u64 ^ 0x3c6e_f372) }, b)
}

/// The hash of two others, in this order.
fn node(a: u64, b: u64) -> u64 {
    mix(a.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(23) ^ b.wrapping_add(0x2545_f491_4f6c_dd1d)).wrapping_add(a)
}

/// The hash of a leaf with this code, or an independent multiplier.
fn salt(code: u64) -> u64 {
    mix(code.wrapping_add(1).wrapping_mul(0xd6e8_feb8_6659_fd93)) | 1
}

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        (mix(self.0) % n as u64) as usize
    }
}

// ---------------------------------------------------------------- environments

/// A field: which coins it asks for, and its value.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Field {
    Is(bool),
    Ask(u8, Box<Field>, Box<Field>),
}

impl fmt::Display for Field {
    /// In Polish notation, such as `a0b01`: ask for `a`; if false give 0, otherwise ask for `b` and give it.
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Field::Is(v) => write!(f, "{}", *v as u8),
            Field::Ask(c, x, y) => write!(f, "{}{}{}", (b'a' + c) as char, x, y),
        }
    }
}

fn parse_field(s: &mut std::iter::Peekable<std::str::Chars>) -> Field {
    match s.next().expect("a field ends early") {
        '0' => Field::Is(false),
        '1' => Field::Is(true),
        c if ('a'..='e').contains(&c) => {
            let x = parse_field(s);
            Field::Ask(c as u8 - b'a', Box::new(x), Box::new(parse_field(s)))
        }
        c => panic!("no field starts with {c}"),
    }
}

/// All fields over the coins not in `used`, with at most `depth` coins on a path.
fn all_fields(coins: u8, depth: usize, used: u32) -> Vec<Field> {
    let mut found = vec![Field::Is(false), Field::Is(true)];
    if depth > 0 {
        for c in (0..coins).filter(|c| used >> c & 1 == 0) {
            let below = all_fields(coins, depth - 1, used | 1 << c);
            for x in &below {
                for y in &below {
                    found.push(Field::Ask(c, Box::new(x.clone()), Box::new(y.clone())));
                }
            }
        }
    }
    found
}

impl Field {
    fn map(&self, coin: &[u8], flip: bool) -> Field {
        match self {
            Field::Is(v) => Field::Is(*v != flip),
            Field::Ask(c, x, y) =>
                Field::Ask(coin[*c as usize], Box::new(x.map(coin, flip)), Box::new(y.map(coin, flip))),
        }
    }
    fn first(&self) -> bool {
        match self {
            Field::Is(v) => *v,
            Field::Ask(_, x, _) => x.first(),
        }
    }
    fn uses(&self) -> u32 {
        match self {
            Field::Is(_) => 0,
            Field::Ask(c, x, y) => 1 << c | x.uses() | y.uses(),
        }
    }
}

fn permutations(n: u8) -> Vec<Vec<u8>> {
    if n == 0 {
        return vec![vec![]];
    }
    permutations(n - 1).into_iter().flat_map(|p| (0..n as usize).map(move |i| {
        let mut q = p.clone();
        q.insert(i, n - 1);
        q
    })).collect()
}

/// The least of the environments that differ by the names of the fields and the coins, and by the values of a field
/// (a piece can exchange its two branches).
fn canonical(fields: &[Field], coins: &[Vec<u8>]) -> Vec<Field> {
    coins.iter().map(|p| {
        let mut fs: Vec<Field> = fields.iter().map(|f| f.map(p, f.first())).collect();
        fs.sort();
        fs
    }).min().unwrap()
}

/// All environments with `n` fields that use exactly the coins `0..coins`, one of each class.
fn environments(n: usize, coins: u8, depth: usize) -> Vec<Vec<Field>> {
    let fields: Vec<Field> = all_fields(coins, depth, 0).into_iter().filter(|f| !f.first()).collect();
    let ways = permutations(coins);
    let mut found = Vec::new();
    let mut at = vec![0usize; n];
    loop {
        let fs: Vec<Field> = at.iter().map(|&i| fields[i].clone()).collect();
        if fs.iter().fold(0, |u, f| u | f.uses()) == (1 << coins) - 1 {
            let mut sorted = fs.clone();
            sorted.sort();
            if canonical(&fs, &ways) == sorted {
                found.push(sorted);
            }
        }
        // the next non-decreasing choice of fields
        let Some(i) = (0..n).rev().find(|&i| at[i] + 1 < fields.len()) else { return found };
        let next = at[i] + 1;
        at[i..].fill(next);
    }
}

/// Whether each coin of the environment has a place of its own, and the coins of the pieces another one. If not, all
/// coins have the place 0.
static PLACES: AtomicBool = AtomicBool::new(false);

fn place(coin: u8) -> u8 {
    if PLACES.load(Relaxed) { coin + 1 } else { 0 }
}

type State = Vec<Option<bool>>;

/// What asking for a field does in a state: coins, each with its place, then a value and the next state.
enum Asked {
    Gives(bool, usize),
    Coin(u8, Box<Asked>, Box<Asked>),
}

struct Env {
    fields: Vec<Field>,
    states: Vec<State>,
    /// `ask[state][field]`
    ask: Vec<Vec<Asked>>,
}

impl Env {
    fn new(fields: Vec<Field>) -> Env {
        let coins = fields.iter().map(|f| 32 - f.uses().leading_zeros()).max().unwrap_or(0) as usize;
        let mut e = Env { fields, states: vec![vec![None; coins]], ask: Vec::new() };
        while e.ask.len() < e.states.len() {
            let from = e.states[e.ask.len()].clone();
            let row = e.fields.clone().iter().map(|f| e.go(f, from.clone())).collect();
            e.ask.push(row);
        }
        e
    }
    fn go(&mut self, f: &Field, mut s: State) -> Asked {
        match f {
            Field::Is(v) => {
                let i = self.states.iter().position(|t| *t == s).unwrap_or_else(|| {
                    self.states.push(s);
                    self.states.len() - 1
                });
                Asked::Gives(*v, i)
            }
            Field::Ask(c, x, y) => match s[*c as usize] {
                Some(b) => self.go(if b { y } else { x }, s),
                None => {
                    s[*c as usize] = Some(false);
                    let a = self.go(x, s.clone());
                    s[*c as usize] = Some(true);
                    Asked::Coin(place(*c), Box::new(a), Box::new(self.go(y, s)))
                }
            },
        }
    }
    /// The states after the fields `g`.
    fn after(&self, g: &[usize]) -> Vec<usize> {
        fn leaves(a: &Asked, out: &mut Vec<usize>) {
            match a {
                Asked::Gives(_, s) => out.push(*s),
                Asked::Coin(_, x, y) => {
                    leaves(x, out);
                    leaves(y, out)
                }
            }
        }
        let mut now = vec![0];
        for &f in g {
            let mut next = Vec::new();
            for s in now {
                leaves(&self.ask[s][f], &mut next);
            }
            next.sort();
            next.dedup();
            now = next;
        }
        now
    }
    fn name(&self) -> String {
        self.fields.iter().map(|f| f.to_string()).collect::<Vec<_>>().join(",")
    }
}

// ---------------------------------------------------------------- orders

type Order = (Vec<usize>, Vec<usize>);

/// Sequences without repetition of the fields `left`, of length at most `most`.
fn sequences(left: &[usize], most: usize) -> Vec<Vec<usize>> {
    let mut found = vec![vec![]];
    if most > 0 {
        for &f in left {
            let rest: Vec<usize> = left.iter().copied().filter(|&g| g != f).collect();
            found.extend(sequences(&rest, most - 1).into_iter().map(|mut s| {
                s.insert(0, f);
                s
            }));
        }
    }
    found
}

/// The orders of `fields_iff`: some fields, the result, some of the fields left but not all, unless one is left.
fn orders(n: usize) -> Vec<Order> {
    (0..1usize << n).flat_map(|m| {
        let (before, left): (Vec<usize>, Vec<usize>) = (0..n).partition(|f| m >> f & 1 == 1);
        let most = if left.len() <= 1 { left.len() } else { left.len() - 1 };
        sequences(&left, most).into_iter().map(move |t| (before.clone(), t))
    }).collect()
}

/// The three orders that REP29 leaves open: the result, then one field.
fn is_open(o: &Order) -> bool {
    o.0.is_empty() && o.1.len() == 1
}

fn order_name(o: &Order) -> String {
    let f = |g: &Vec<usize>| g.iter().map(|x| format!("x{} ", x + 1)).collect::<String>();
    format!("({}y {})", f(&o.0), f(&o.1)).replace(" )", ")")
}

// ---------------------------------------------------------------- pieces

#[derive(Clone, PartialEq, Eq, Hash)]
enum Piece {
    Gives(bool),
    Toss(Box<Piece>, Box<Piece>),
    Field(usize, Box<Piece>, Box<Piece>),
}

impl fmt::Display for Piece {
    /// Polish notation: `0`, `1`, `t` for a coin, and the number of a field, each followed by its two branches.
    /// A branch that is written once as `;p` is the same for both answers.
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (head, x, y) = match self {
            Piece::Gives(v) => return write!(f, "{}", if *v { "T" } else { "F" }),
            Piece::Toss(x, y) => ("t".to_string(), x, y),
            Piece::Field(i, x, y) => (format!("{}", i + 1), x, y),
        };
        if x == y { write!(f, "{head};{x}") } else { write!(f, "{head}({x}|{y})") }
    }
}

fn parse_piece(s: &mut std::iter::Peekable<std::str::Chars>) -> Piece {
    let head = s.next().expect("a piece ends early");
    let branches = |s: &mut std::iter::Peekable<std::str::Chars>| match s.next() {
        Some(';') => {
            let x = parse_piece(s);
            (Box::new(x.clone()), Box::new(x))
        }
        Some('(') => {
            let x = parse_piece(s);
            assert_eq!(s.next(), Some('|'));
            let y = parse_piece(s);
            assert_eq!(s.next(), Some(')'));
            (Box::new(x), Box::new(y))
        }
        c => panic!("unexpected {c:?}"),
    };
    match head {
        'F' => Piece::Gives(false),
        'T' => Piece::Gives(true),
        't' => {
            let (x, y) = branches(s);
            Piece::Toss(x, y)
        }
        c => {
            let (x, y) = branches(s);
            Piece::Field(c.to_digit(10).unwrap() as usize - 1, x, y)
        }
    }
}

impl Piece {
    fn depth(&self) -> usize {
        match self {
            Piece::Gives(_) => 0,
            Piece::Toss(x, y) | Piece::Field(_, x, y) => 1 + x.depth().max(y.depth()),
        }
    }
}

/// A second evaluator, without hashes and without the states above: every run of an order, as its word, a place
/// and an alternative for each coin, and its values.
fn see(fields: &[Field], p: &Piece, o: &Order) -> Vec<(String, String)> {
    /// What is still to do, last first.
    #[derive(Clone)]
    enum Todo<'a> {
        Field(usize),
        Piece(&'a Piece),
        /// go on in a field, and then in a branch of a piece, or show the value
        In(&'a Field, Option<(&'a Piece, &'a Piece)>),
    }
    let mut stack = vec![];
    let mut todo: Vec<Todo> = o.1.iter().rev().map(|&f| Todo::Field(f)).collect();
    todo.push(Todo::Piece(p));
    todo.extend(o.0.iter().rev().map(|&f| Todo::Field(f)));
    stack.push((String::new(), String::new(), [None::<bool>; 8], todo));
    let mut out = vec![];
    while let Some((word, mut vals, known, mut todo)) = stack.pop() {
        match todo.pop() {
            None => out.push((word, vals)),
            Some(Todo::Field(f)) => {
                todo.push(Todo::In(&fields[f], None));
                stack.push((word, vals, known, todo));
            }
            Some(Todo::Piece(Piece::Gives(v))) => {
                vals.push(if *v { 'T' } else { 'F' });
                stack.push((word, vals, known, todo));
            }
            Some(Todo::Piece(Piece::Toss(x, y))) => for (b, z) in [(false, x), (true, y)] {
                let mut t = todo.clone();
                t.push(Todo::Piece(z));
                stack.push((format!("{word}0{}", b as u8), vals.clone(), known, t));
            },
            Some(Todo::Piece(Piece::Field(f, x, y))) => {
                todo.push(Todo::In(&fields[*f], Some((x, y))));
                stack.push((word, vals, known, todo));
            }
            Some(Todo::In(Field::Is(v), then)) => {
                match then {
                    Some((x, y)) => todo.push(Todo::Piece(if *v { y } else { x })),
                    None => vals.push(if *v { '1' } else { '0' }),
                }
                stack.push((word, vals, known, todo));
            }
            Some(Todo::In(Field::Ask(c, x, y), then)) => match known[*c as usize] {
                Some(b) => {
                    todo.push(Todo::In(if b { y } else { x }, then));
                    stack.push((word, vals, known, todo));
                }
                None => for (b, z) in [(false, x), (true, y)] {
                    let mut t = todo.clone();
                    t.push(Todo::In(z, then));
                    let mut k = known;
                    k[*c as usize] = Some(b);
                    stack.push((format!("{word}{}{}", place(*c), b as u8), vals.clone(), k, t));
                },
            },
        }
    }
    out.sort();
    out
}

fn differing(fields: &[Field], p: &Piece, q: &Piece) -> Vec<Order> {
    orders(fields.len()).into_iter().filter(|o| see(fields, p, o) != see(fields, q, o)).collect()
}

// ---------------------------------------------------------------- all pieces of a depth

const TOSS: u8 = 254;
const LEAF: u8 = 255;

/// The pieces of at most some depth, one for each behaviour.
struct Level<'a> {
    env: &'a Env,
    lists: Vec<Vec<usize>>,
    leaves: Vec<Piece>,
    /// how each piece is made: `LEAF` and a number, or a question and its two branches
    made: Vec<(u8, u32, u32)>,
    /// `seen[piece * states * lists + state * lists + list]`: the hash of what the list shows after the piece
    seen: Vec<u64>,
    known: HashMap<u128, u32>,
    /// for each field, whether it can give false and true
    gives: Vec<[bool; 2]>,
}

impl<'a> Level<'a> {
    fn new(env: &'a Env, leaves: Vec<Piece>) -> Level<'a> {
        let n = env.fields.len();
        let lists = sequences(&(0..n).collect::<Vec<_>>(), if n <= 1 { n } else { n - 1 });
        fn values(f: &Field, g: &mut [bool; 2]) {
            match f {
                Field::Is(v) => g[*v as usize] = true,
                Field::Ask(_, x, y) => {
                    values(x, g);
                    values(y, g)
                }
            }
        }
        let gives = env.fields.iter().map(|f| {
            let mut g = [false; 2];
            values(f, &mut g);
            g
        }).collect();
        let mut l = Level { env, lists, leaves: leaves.clone(), made: vec![], seen: vec![], known: HashMap::new(), gives };
        for (i, p) in leaves.iter().enumerate() {
            let mut row = Vec::with_capacity(l.width());
            for s in 0..env.states.len() {
                for t in 0..l.lists.len() {
                    row.push(l.leaf(p, s, &l.lists[t]));
                }
            }
            l.add((LEAF, i as u32, 0), &row);
        }
        l
    }
    fn width(&self) -> usize {
        self.env.states.len() * self.lists.len()
    }
    fn leaf(&self, p: &Piece, s: usize, t: &[usize]) -> u64 {
        fn asked(a: &Asked, f: &mut dyn FnMut(bool, usize) -> u64) -> u64 {
            match a {
                Asked::Gives(v, s) => f(*v, *s),
                Asked::Coin(p, x, y) => {
                    let h = asked(x, f);
                    wait(*p, h, asked(y, f))
                }
            }
        }
        fn rest(e: &Env, s: usize, t: &[usize], code: u64) -> u64 {
            match t.split_first() {
                None => salt(code),
                Some((&f, t)) => asked(&e.ask[s][f], &mut |v, s| rest(e, s, t, code * 2 + v as u64)),
            }
        }
        match p {
            Piece::Gives(v) => rest(self.env, s, t, 2 + *v as u64),
            Piece::Toss(x, y) => wait(0, self.leaf(x, s, t), self.leaf(y, s, t)),
            Piece::Field(f, x, y) => asked(&self.env.ask[s][*f], &mut |v, s| self.leaf(if v { y } else { x }, s, t)),
        }
    }
    fn add(&mut self, how: (u8, u32, u32), row: &[u64]) {
        let mut key = (7u64, 11u64);
        for &h in row {
            key = (node(key.0, h), node(h, key.1));
        }
        let next = self.made.len() as u32;
        if *self.known.entry((key.0 as u128) << 64 | key.1 as u128).or_insert(next) == next {
            self.made.push(how);
            self.seen.extend_from_slice(row);
        }
    }
    /// What the piece made of `op` and two branches shows in the state `s`, by the list `t`.
    fn compose(&self, a: &Asked, x: usize, y: usize, t: usize) -> u64 {
        match a {
            Asked::Gives(v, s) =>
                self.seen[(if *v { y } else { x }) * self.width() + s * self.lists.len() + t],
            Asked::Coin(p, l, r) => wait(*p, self.compose(l, x, y, t), self.compose(r, x, y, t)),
        }
    }
    fn cell(&self, op: u8, x: usize, y: usize, s: usize, t: usize) -> u64 {
        if op == TOSS {
            let at = s * self.lists.len() + t;
            wait(0, self.seen[x * self.width() + at], self.seen[y * self.width() + at])
        } else {
            self.compose(&self.env.ask[s][op as usize], x, y, t)
        }
    }
    /// All questions with their branches; where only one answer is possible, one branch counts.
    fn steps(&self, mut f: impl FnMut(u8, usize, usize)) {
        let n = self.made.len();
        for op in (0..self.env.fields.len() as u8).chain([TOSS]) {
            for x in 0..n {
                if op != TOSS && !(self.gives[op as usize][0] && self.gives[op as usize][1]) {
                    f(op, x, x);
                    continue;
                }
                for y in 0..n {
                    f(op, x, y);
                }
            }
        }
    }
    /// One question more on top.
    fn grow(&mut self) {
        let mut todo = Vec::new();
        self.steps(|op, x, y| todo.push((op, x, y)));
        for (op, x, y) in todo {
            let mut row = Vec::with_capacity(self.width());
            for s in 0..self.env.states.len() {
                for t in 0..self.lists.len() {
                    row.push(self.cell(op, x, y, s, t));
                }
            }
            self.add((op, x as u32, y as u32), &row);
        }
    }
    fn piece(&self, (op, x, y): (u8, u32, u32)) -> Piece {
        if op == LEAF {
            return self.leaves[x as usize].clone();
        }
        let sub = |i: u32| Box::new(self.piece(self.made[i as usize]));
        if op == TOSS { Piece::Toss(sub(x), sub(y)) } else { Piece::Field(op as usize, sub(x), sub(y)) }
    }
    /// The places in a row that each order reads.
    fn reads(&self, os: &[Order]) -> Vec<Vec<(usize, usize)>> {
        os.iter().map(|(g, t)| {
            let t = self.lists.iter().position(|l| l == t).unwrap();
            self.env.after(g).into_iter().map(|s| (s, t)).collect()
        }).collect()
    }
}

struct Hit {
    env: String,
    one: Piece,
    two: Piece,
    orders: Vec<Order>,
}

/// Checks a pair by direct simulation; the orders it differs in must be exactly `may`, or fewer.
fn confirm(env: &Env, one: Piece, two: Piece, may: &dyn Fn(&Order) -> bool) -> Hit {
    let orders = differing(&env.fields, &one, &two);
    assert!(!orders.is_empty() && orders.iter().all(may), "the simulation disagrees with the hashes (a collision?)");
    Hit { env: env.name(), one, two, orders }
}

impl fmt::Display for Hit {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let os: Vec<String> = self.orders.iter().map(order_name).collect();
        write!(f, "env {}  pieces {}  /  {}  (depth {}, {})  differ in {}", self.env, self.one, self.two,
            self.one.depth(), self.two.depth(), os.join(" "))
    }
}

/// What a search asks of a pair in one order: to agree, to differ in one of these at least, or nothing.
#[derive(Clone, Copy, PartialEq)]
enum Ask {
    Agree,
    Differ,
    Any,
}

/// Agree in the orders with `keep` and differ in one of the others.
fn only(keep: bool) -> Ask {
    if keep { Ask::Agree } else { Ask::Differ }
}

/// All pieces with one question more than `l` has. Is there a pair as `ask` says? Returns how many pieces were compared, and a pair. To bound the memory, large searches go by
/// parts: pieces that agree have the same hash, and so are in the same part.
fn separate(l: &Level, os: &[Order], ask: &dyn Fn(&Order) -> Ask) -> (usize, Option<Hit>) {
    let mut all = l.leaves.len();
    l.steps(|_, _, _| all += 1);
    let parts = all.div_ceil(40_000_000) as u64;
    (all, (0..parts).find_map(|part| separate_part(l, os, ask, part, parts)))
}

fn separate_part(l: &Level, os: &[Order], ask: &dyn Fn(&Order) -> Ask, part: u64, parts: u64) -> Option<Hit> {
    let reads = l.reads(os);
    let mut plan: Vec<(usize, usize, u64, u64)> = Vec::new(); // state, list, weight if they must agree, weight if they must differ
    for (i, r) in reads.iter().enumerate() {
        for &(s, t) in r {
            let w = salt((i * 1000 + s) as u64 ^ 0x5bd1_e995_0000);
            match ask(&os[i]) {
                Ask::Agree => plan.push((s, t, w, 0)),
                Ask::Differ => plan.push((s, t, 0, w)),
                Ask::Any => {}
            }
        }
    }
    plan.sort();
    // the same place read by several orders is computed once
    let mut merged: Vec<(usize, usize, u64, u64)> = Vec::new();
    for (s, t, a, b) in plan {
        match merged.last_mut() {
            Some(m) if (m.0, m.1) == (s, t) => {
                m.2 = m.2.wrapping_add(a);
                m.3 = m.3.wrapping_add(b);
            }
            _ => merged.push((s, t, a, b)),
        }
    }
    let mut found: Vec<(u64, u64, u64)> = Vec::new();
    let mut put = |how: (u8, u32, u32), cell: &dyn Fn(usize, usize) -> u64| {
        let (mut a, mut b) = (0u64, 0u64);
        for &(s, t, u, v) in &merged {
            let h = cell(s, t);
            a = a.wrapping_add(h.wrapping_mul(u));
            b = b.wrapping_add(h.wrapping_mul(v));
        }
        if parts > 1 && (a >> 32) % parts != part {
            return;
        }
        found.push((a, b, (how.0 as u64) << 56 | (how.1 as u64) << 28 | how.2 as u64));
    };
    assert!(l.made.len() < 1 << 28);
    for (i, _) in l.leaves.iter().enumerate() {
        put((LEAF, i as u32, 0), &|s, t| l.leaf(&l.leaves[i], s, &l.lists[t]));
    }
    l.steps(|op, x, y| put((op, x as u32, y as u32), &|s, t| l.cell(op, x, y, s, t)));
    found.sort_unstable();
    let pair = found.windows(2).find(|w| w[0].0 == w[1].0 && w[0].1 != w[1].1);
    let piece = |w: u64| l.piece(((w >> 56) as u8, (w >> 28 & 0xfff_ffff) as u32, (w & 0xfff_ffff) as u32));
    pair.map(|w| confirm(l.env, piece(w[0].2), piece(w[1].2), &|o| ask(o) != Ask::Agree))
}

fn results() -> Vec<Piece> {
    vec![Piece::Gives(false), Piece::Gives(true)]
}

fn level(env: &Env, leaves: Vec<Piece>, depth: usize) -> Level<'_> {
    let mut l = Level::new(env, leaves);
    for _ in 0..depth {
        l.grow();
    }
    l
}

// ---------------------------------------------------------------- the searches

fn parse_env(s: &str) -> Env {
    Env::new(s.split(',').map(|f| parse_field(&mut f.chars().peekable())).collect())
}

/// Runs `f` on all items with four threads, in a fixed order of output.
fn parallel<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let (next, out) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Relaxed);
                if i >= items.len() {
                    break;
                }
                let r = f(&items[i]);
                out.lock().unwrap().push((i, r));
                if (i + 1) % 1000 == 0 {
                    eprintln!("{} of {}", i + 1, items.len());
                }
            });
        }
    });
    let mut out = out.into_inner().unwrap();
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}

fn needed(o: &Order) -> bool {
    !is_open(o)
}

/// The search proper: every environment, all pieces of the depth.
fn sweep(envs: Vec<Vec<Field>>, depth: usize) {
    let os = orders(3);
    let rows = parallel(&envs, |fs| {
        let env = Env::new(fs.clone());
        let l = level(&env, results(), depth - 1);
        separate(&l, &os, &|o| only(needed(o)))
    });
    let pieces: usize = rows.iter().map(|r| r.0).sum();
    let hits: Vec<&Hit> = rows.iter().filter_map(|r| r.1.as_ref()).collect();
    println!("{} environments, pieces of depth {depth}: {pieces} pieces compared, {} environments with a pair",
        envs.len(), hits.len());
    for h in hits {
        println!("HIT {h}");
    }
}

/// Which of the known needed orders does the same search find, when it is the only one that may differ?
fn power(envs: Vec<Vec<Field>>, depth: usize) {
    let os = orders(envs[0].len());
    let rows: Vec<Vec<Option<Hit>>> = parallel(&envs, |fs| {
        let env = Env::new(fs.clone());
        let l = level(&env, results(), depth - 1);
        os.iter().map(|o| separate(&l, &os, &|p| only(p != o)).1).collect()
    });
    for (i, o) in os.iter().enumerate() {
        let hits: Vec<&Hit> = rows.iter().filter_map(|r| r[i].as_ref()).collect();
        println!("only {}: {} of {} environments{}", order_name(o), hits.len(), envs.len(),
            hits.iter().min_by_key(|h| h.to_string().len()).map(|h| format!("; {h}")).unwrap_or_default());
    }
}

/// Pairs of small pieces, one for each set of orders that a pair of depth 2 can differ in, the smallest sets first.
fn library(env: &Env, os: &[Order], most: usize) -> Vec<Hit> {
    let l = level(env, results(), 2);
    let rows: Vec<Vec<u64>> = {
        let reads = l.reads(os);
        (0..l.made.len()).map(|p| reads.iter().map(|r| r.iter().fold(0, |h, &(s, t)| {
            node(h, l.seen[p * l.width() + s * l.lists.len() + t])
        })).collect()).collect()
    };
    let mut found: HashMap<u32, (usize, usize)> = HashMap::new();
    for q in 0..rows.len() {
        for p in 0..q {
            let set = (0..os.len()).filter(|&i| rows[p][i] != rows[q][i]).fold(0, |m, i| m | 1 << i);
            if set != 0 {
                found.entry(set).or_insert((p, q));
            }
        }
    }
    let mut sets: Vec<(u32, (usize, usize))> = found.into_iter().collect();
    sets.sort_by_key(|(m, _)| (m.count_ones(), *m));
    sets.truncate(most);
    sets.into_iter().map(|(_, (p, q))| confirm(env, l.piece(l.made[p]), l.piece(l.made[q]), &|_| true)).collect()
}

/// Deeper pieces: two pieces `e` and `e'` that differ for some clients stand at the ends of all contexts of depth 3, in
/// every arrangement, and then the pairs found that way once more. The results alone are the case of depth 3.
fn deep(envs: Vec<Vec<Field>>, most: usize) {
    let os = orders(3);
    let rows = parallel(&envs, |fs| {
        let env = Env::new(fs.clone());
        let mut lib = library(&env, &os, most);
        let first = lib.len();
        // sets of orders to find a pair for: each of the 23 alone, and those with certain fields before the result
        let mut goals: Vec<HashSet<Order>> = os.iter().filter(|o| needed(o)).map(|o| HashSet::from([o.clone()])).collect();
        goals.extend((1..7usize).map(|m| os.iter().filter(|o| (0..3).all(|f| m >> f & 1 == 0 || o.0.contains(&f)))
            .cloned().collect()));
        let within = |h: &Hit, g: &HashSet<Order>| h.orders.iter().all(|o| g.contains(o));
        let (mut count, mut depth, mut at, mut hit) = (0, 0, 0, None);
        while at < lib.len() && hit.is_none() {
            let l = level(&env, vec![lib[at].one.clone(), lib[at].two.clone()], 2);
            let (n, h) = separate(&l, &os, &|o| only(needed(o)));
            count += n;
            depth = depth.max(3 + lib[at].one.depth().max(lib[at].two.depth()));
            hit = h;
            for g in &goals {
                if hit.is_none() && !lib.iter().any(|h| within(h, g)) {
                    lib.extend(separate(&l, &os, &|p| only(!g.contains(p))).1);
                }
            }
            at += 1;
        }
        let alone: Vec<Order> = goals[..23].iter().filter(|g| lib.iter().any(|h| within(h, g))).flatten().cloned().collect();
        (env.name(), first, lib.len(), count, depth, alone, hit)
    });
    let found: HashSet<&Order> = rows.iter().flat_map(|r| &r.5).collect();
    let names: Vec<String> = os.iter().filter(|o| found.contains(o)).map(order_name).collect();
    println!("{} environments; {} of the 23 orders found alone in some environment: {}", envs.len(), names.len(),
        names.join(" "));
    for (name, first, all, count, depth, alone, hit) in &rows {
        println!("env {name}: {first} small pairs and {} deeper ones, {count} pieces compared, of depth up to {depth}; {} of the 23 orders found alone; {}",
            all - first, alone.len(), hit.as_ref().map(|h| format!("HIT {h}")).unwrap_or("no pair".into()));
    }
}

/// If one of the 23 is left out as well, can the open orders differ? This shows which tests they rest on.
fn lean(envs: Vec<Vec<Field>>, depth: usize) {
    let os = orders(3);
    let rows: Vec<Vec<Option<Hit>>> = parallel(&envs, |fs| {
        let env = Env::new(fs.clone());
        let l = level(&env, results(), depth - 1);
        os.iter().filter(|o| needed(o)).map(|o| {
            // a pair that differs in an open order, and in no other of the 23 than `o`
            separate(&l, &os, &|p| if p == o { Ask::Any } else { only(needed(p)) }).1
        }).collect()
    });
    for (i, o) in os.iter().filter(|o| needed(o)).enumerate() {
        let hits: Vec<&Hit> = rows.iter().filter_map(|r| r[i].as_ref()).collect();
        println!("without {}: {} environments{}", order_name(o), hits.len(),
            hits.iter().min_by_key(|h| h.to_string().len()).map(|h| format!("; {h}")).unwrap_or_default());
    }
}

/// A row of the table in `Cleap/Tests/REP33Separate.lean`.
fn lean_row(h: &Hit) -> String {
    fn field(f: &Field) -> String {
        match f {
            Field::Is(v) => format!(".is {v}"),
            Field::Ask(c, x, y) => format!(".ask {c} ({}) ({})", field(x), field(y)),
        }
    }
    fn piece(p: &Piece) -> String {
        match p {
            Piece::Gives(v) => format!(".gives {v}"),
            Piece::Toss(x, y) => format!(".toss ({}) ({})", piece(x), piece(y)),
            Piece::Field(f, x, y) => format!(".field {f} ({}) ({})", piece(x), piece(y)),
        }
    }
    let names = |g: &Vec<usize>| g.iter().map(|&f| ["x₁", "x₂", "x₃"][f]).collect::<Vec<_>>().join(", ");
    format!("  ⟨⟨{}⟩,\n    {},\n    {},\n    [{}]⟩",
        parse_env(&h.env).fields.iter().map(field).collect::<Vec<_>>().join(", "), piece(&h.one), piece(&h.two),
        h.orders.iter().map(|o| format!("([{}], [{}])", names(&o.0), names(&o.1))).collect::<Vec<_>>().join(", "))
}

/// Pairs for the comparison with Lean: from each environment `each` pairs that differ in different sets of orders, evenly
/// spread from the smallest set to the largest.
fn rows(envs: Vec<Vec<Field>>, each: usize) {
    let os = orders(3);
    let mut seen: HashSet<Vec<Order>> = HashSet::new();
    let mut out = Vec::new();
    for fs in envs {
        let env = Env::new(fs);
        let new: Vec<Hit> = library(&env, &os, usize::MAX).into_iter().filter(|h| !seen.contains(&h.orders)).collect();
        let step = (new.len() / each).max(1);
        for h in new.into_iter().step_by(step).take(each) {
            seen.insert(h.orders.clone());
            out.push(lean_row(&h));
        }
    }
    println!("{}", out.join(",\n"));
}

fn sample(mut envs: Vec<Vec<Field>>, count: usize, seed: u64) -> Vec<Vec<Field>> {
    let mut r = Random(seed);
    let all = envs.len();
    for i in 0..count.min(all) {
        let j = i + r.below(all - i);
        envs.swap(i, j);
    }
    envs.truncate(count);
    envs
}

fn choose(args: &[String]) -> Vec<Vec<Field>> {
    if let Some(list) = args[0].strip_prefix("env=") {
        return list.split('/').map(|e| parse_env(e).fields).collect();
    }
    let num = |i: usize| args[i].parse::<usize>().expect("a number");
    let envs = environments(num(0), num(1) as u8, num(2));
    if args.len() > 4 { sample(envs, num(4), num(3) as u64) } else { envs }
}

fn main() {
    let mut args: Vec<String> = env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "places") {
        args.remove(0);
        PLACES.store(true, Relaxed);
    }
    let at = args.get(1).map(|d| d.parse::<usize>());
    match (args.first().map(|s| s.as_str()), at) {
        (Some("count"), _) => println!("{}", choose(&args[1..]).len()),
        (Some("sweep"), Some(Ok(d))) => sweep(choose(&args[2..]), d),
        (Some("power"), Some(Ok(d))) => power(choose(&args[2..]), d),
        (Some("lean"), Some(Ok(d))) => lean(choose(&args[2..]), d),
        (Some("deep"), Some(Ok(d))) => deep(choose(&args[2..]), d),
        (Some("rows"), Some(Ok(d))) => rows(choose(&args[2..]), d),
        (Some("row"), _) => {
            let [one, two] = [2, 3].map(|i| parse_piece(&mut args[i].chars().peekable()));
            println!("{}", lean_row(&confirm(&parse_env(&args[1]), one, two, &|_| true)));
        }
        (Some("classes"), Some(Ok(d))) => for fs in choose(&args[2..]) {
            let env = Env::new(fs);
            let l = level(&env, results(), d);
            let mut next = 0u64;
            l.steps(|_, _, _| next += 1);
            println!("env {}: {} states, {} classes of depth {d}, {next} pieces of depth {}", env.name(), env.states.len(),
                l.made.len(), d + 1);
        },
        (Some("check"), _) => {
            let env = parse_env(&args[1]);
            let [p, q] = [2, 3].map(|i| parse_piece(&mut args[i].chars().peekable()));
            println!("{}", differing(&env.fields, &p, &q).iter().map(order_name).collect::<Vec<_>>().join(" "));
        }
        _ => println!("separate [places] sweep|power|lean DEPTH ENVIRONMENTS, or: deep PAIRS ENVIRONMENTS, check|row ENV PIECE PIECE,\n\
            rows EACH ENVIRONMENTS, count ENVIRONMENTS\n\
            ENVIRONMENTS: FIELDS COINS FIELDDEPTH [SEED COUNT], or env=a01,b01,ab0101/..."),
    }
}
