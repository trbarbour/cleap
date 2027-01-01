# Report: step CA38M (how far the next end can be)

1 January 2027 · Claude for Timothy Barbour · Brief CA38M in `doc/TASK-AGDA-CA38.md` (#1701) · Trace [`doc/trace/CA38M.md`](../trace/CA38M.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38M/`](../../agda/clients/CA38M), [`agda/test/refused/CA38M/`](../../agda/test/refused/CA38M), [`agda/ca38m/`](../../agda/ca38m)

## 1. Answer

**The gap is never larger than three transitions.** A client has seen the first replies of a search that began with no decisions. If that search can still go on, it can be over exactly three transitions later. This holds for every first limit, however much was seen.

| First limit | The search can be over here: first later end at most | It can't be over here |
| --- | ---: | ---: |
| 0, after one transition | 3 | |
| 0, after two or more | 2 | 2 |
| 1 | 2 | 2 (only 1 was seen) |
| 2 and more | 3 | 2 |

- **Three is needed for each first limit F from 2 on.** The replies are F + 1 without an answer, one answer, one without, and F answers. For F = 2 these are the seven replies of CA37M: no no no yes no yes yes. Such a search is over there, or not before the third transition from there.
- **The number of transitions seen** doesn't enter the bound. It matters in two ways. With the first limit 0 three occurs after the first transition only, and this is proved. With a larger one the first gap of three was seen after 2F + 3 transitions, and this is computed for F = 2 to 5.
- **Four kinds of beginnings** are kept apart: no search gives these replies; each search that does is over here; it can be over here or later; it can be over only later. `kind-of` computes the kind, with the first later end.

**What it is good for.** To find out whether a search can go on at all, ask for one end: three transitions from here. CA37M had to look for any later end, without knowing how far to look with real trees.

## 2. How it works

CA37M keeps of a search only its places: the limits of the n subtrees of this round, and how many, w, wait for the next. The nearest end is n transitions away, and 2w + 1 more if w isn't 0.

Take any way to places from which the end is three or more away. One silent transition of it can be something else, so that less is left. A new choice that has to wait can be a failure. A choice that was made before can be one, too. And a choice that is opened can be one that was made before. Less is left after such a change, but never nothing, unless exactly one choice waits and no subtree is there. That case is three transitions. Every other case comes down to one or two.

With the first limits 0 and 1 even that one waiting choice can be avoided: if it waits, a subtree with limit 0 can be left in its place.

## 3. What is proved

For every first limit, all replies after at least one transition, and all trees with any kind of answers.

| Statement | Name |
| --- | --- |
| If some later end is possible, the one three transitions later is | `Gap.gap` |
| If the search can't be over here, the one two transitions later is | `gap-two` |
| The same with the first limit 1, and with 0 after two transitions | `gap-one`, `gap-small` |
| The first later end is at most three away | `first-later` |
| What each kind says of all trees that fit, with trees for all ends that it allows | `Kinds.is-right` |
| If some tree's search goes on, some tree's search is over after just three more | `a-near-tree` |
| For each first limit from 2 on, the beginning above is over there or from the third transition on | `Tight.tight` |

The statements are about CA37M's own `can-end` and `possible`, and with its `sound`, `refuted` and `complete` about the search itself. `is-right` and `a-near-tree` need one answer of the right type, for the trees that have to give one.

**Before the first transition** there is no such kind. A search can be over after one transition, and then not before the third, or the fourth with the first limit 0. So there, too, no gap is larger than three. CA37M has these cases by hand.

**Not proved:** that no shorter beginning needs three, and whether three is still needed after any number of transitions. With the first limit 2 it was not seen behind the ninth transition, in a search of all states up to 18, and with 3 not behind the nineteenth, up to 30.

## 4. Small cases

All numbers are written by hand in `Controls`.

| First limit | Seen | Kind |
| ---: | --- | --- |
| 0 | no | here, or 3 later |
| 0 | no no | only later, by 2 |
| 0 | no no no no no yes yes | here, or 2 later |
| 2 | no no no yes no yes yes | here, or 3 later |
| 2 | the same without the last answer | here, or 1 later |
| 2 | the same with one more answer | no search |
| 1 | no no no yes no yes yes | only here |
| 3 | no no no yes no yes yes | here, or 1 later |
| 3 | no no no no yes no yes yes yes | here, or 3 later |
| 2 | no no no yes no yes yes no | only later, by 2 |

For the fourth row the proof makes two trees, one for each end (`the-trees`, `here-tree`, `three-tree`).

**Checks that must fail,** each with an accepted neighbour in the same file: `TwoIsEnough`, a distance of two for the fourth row. `OverHere`, the end right after two silent transitions with the first limit 0. `AnyLimit`, a distance of three for the same replies with the first limit 3.

No closed proof here is slow. `Controls` is a leaf: no other module of the step imports it. It is one of the roots in `agda/ca38m/roots.txt` and in the inventory. In a copy with one number changed, `caf2/run.sh roots` stopped there: `3 != 2`.

## 5. The compiled client

The model in `run.py check` is CA37M's: it searches real trees, with the decisions of each path. It has no rule for ends, and doesn't know that three is the most. No proof is compiled in.

- **All small searches:** 96,810 with five first limits and up to 11 transitions. For each of 2,550 beginnings of 1 to 8 transitions the client gives the kind that these searches show.
- **Longer beginnings:** first limits 0 to 5 and up to 14 transitions, one for each of 9,419 sets of states. All kinds agree. The largest distances are in the table below.
- **The tight beginnings:** for the first limits 2 to 9 there are trees for the ends 0, 3 and 4, and none for 1 and 2. The compiled search of these trees gives the replies and ends.
- **GHC's count** of places from which the client goes on agrees with the model in five cases. `kind-of` looks at no place more than `possible` does.

| First limit | Where a distance of 3 was seen, up to 14 transitions |
| ---: | --- |
| 0 | after 1 |
| 1 | nowhere |
| 2 | after 7, 8 and 9 |
| 3 | after 9 and each later one |
| 4 | after 11 and each later one |
| 5 | after 13 and 14 |

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 5 ms (4 to 5). No run was stopped by a limit. All samples are in [`agda/ca38m/recorded/`](../../agda/ca38m/recorded).

| First limit | Beginning | Transitions | Kind: median ms (range) | CA37M's ends: median ms (range) | MB | Most live MB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 2 | three away | 7 | 5 (5 to 6) | 5 (4 to 6) | 0.1 | 0.05 |
| 6 | three away | 15 | 5 (5 to 6) | 5 (4 to 6) | 0.1 | 0.05 |
| 10 | three away | 23 | 18 (17 to 19) | 17 (17 to 18) | 0.4 | 0.11 |
| 3 | silent | 20 | 7 (6 to 9) | 7 (6 to 7) | 0.4 | 0.08 |
| 0 | silent | 80 | 313 (311 to 344) | 315 (311 to 334) | 8.9 | 0.28 |

MB are allocated. The most live data is from a separate run in which every collection is a complete one (`-G1`). The kind costs what CA37M's ends cost, and the bound doesn't make it cheaper: all places are still gone through.

## 6. Limits

- The replies must come from the beginning of a search without decisions, with a known first limit. With decisions at the start a subtree could repeat one at once, and this isn't treated.
- The theorem allows any tree. For one query the next end can be much further away. Three is how near some search with these replies ends, and not how near this one does.
- One compiler.

## 7. Recommendation

1. Use `kind-of` where a client shows someone what is known about a cut search. "Can't be over yet" and "must be over" are both certain.
2. Don't plan pages with the distance. As CA37M showed, a possible end that is wrong can give too little credit.
3. Nothing in Saved is changed, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca38m/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca38m/run.py check'` (7 minutes), and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=ee6f58ca95016c5ff6ebb078d4919f7ee78657e3 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
