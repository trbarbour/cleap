// Step REP111: find the certificates in Cleap/Tests/REP111First.lean, REP111Others.lean and REP111Six.lean, by
// scripts/rep72/certificate.rs. Nothing relies on this program: a wrong certificate makes the check in Lean fail.
//
//     rustc -O -o /tmp/certificate scripts/rep111/certificate.rs
//     /tmp/certificate first     # the items of `first`, 1 min
//     /tmp/certificate others    # the items of `others`, 1 min
//     /tmp/certificate all       # the items of `items`, 15 s
//
// An arrangement of six letters is given by the letter in the middle of each triple, in the order `abc`, `abd`, `abe`, ...

#[allow(dead_code)] // what only the other steps use
mod search {
    include!("../rep72/certificate.rs");

    /// Four arrangements that no table has, though the search of step REP72 for seven letters doesn't need them.
    const FIRST: &str = "cbefcacefecbcefedcfe";
    const OTHERS: [&str; 3] = ["bbafdefefebcfdfbefee", "babbdacddfcbbefbdded", "cbeacacefecbcededcfe"];
    /// The one that is left, up to names and direction.
    const REAL: &str = "bbaadefedabccdffedcf";

    pub fn run(what: &str) {
        let set = Settings { look: 60, slope: 20.0, short: 12, probe: 8 };
        let six = problem(6, 6);
        let hard: Vec<(usize, &str)> = BAD.iter().map(|m| (4, *m)).chain(HARD.iter().map(|m| (6, *m))).collect();
        let mut old = vec![];
        let tops = refute_all(&six, &hard, &set, &mut old);
        if what == "all" {
            let short = problem(6, 3);
            let words = |r: &[usize]| r.iter().map(|&w| short.index[&six.words[w]]).collect();
            let mut refuted: Vec<Refuted> =
                tops.iter().map(|&t| Refuted { words: words(&old[t].words), tree: None }).collect();
            for m in [FIRST, OTHERS[1], OTHERS[0], OTHERS[2], REAL] {
                let start = triples(&short, 6, m).into_iter().filter(|&w| short.words[w].len() > 1).collect();
                refuted.push(Refuted { words: start, tree: None });
            }
            let given = refuted.len();
            let (s, failed) = short.start(&triples(&short, 0, ""));
            assert!(failed.is_none());
            let (tree, needed) = short.refute(&s, 0, &set, &mut refuted);
            short.remember(tree, &needed, &mut refuted);
            let last = refuted.len() - 1;
            return print(&short, &refuted, given, 6, &[last]);
        }
        let mut refuted: Vec<Refuted> = items(&six, &old, &tops)
            .iter()
            .map(|(i, _, _)| Refuted { words: old[*i].words.clone(), tree: None })
            .collect();
        let given = refuted.len();
        let goals: Vec<(usize, &str)> = match what {
            "first" => vec![(6, FIRST)],
            "others" => OTHERS.iter().map(|m| (6, *m)).collect(),
            _ => panic!("first, others or all"),
        };
        let tops = refute_all(&six, &goals, &set, &mut refuted);
        print(&six, &refuted, given, 6, &tops);
    }
}

fn main() {
    search::run(&std::env::args().nth(1).expect("first, others or all"));
}
