# Report: step CA37M (which ends fit what was seen of a search)

31 December 2026 · Claude for Timothy Barbour · Brief CA37M in `doc/TASK-AGDA-CA37.md` (#1637) · Trace [`doc/trace/CA37M.md`](../trace/CA37M.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37M/`](../../agda/clients/CA37M), [`agda/test/refused/CA37M/`](../../agda/test/refused/CA37M), [`agda/ca37m/`](../../agda/ca37m)

## 1. Answer

A client has seen the first replies of a search that began with no decisions: for each transition whether it gave an answer, and that the search wasn't over before it. Its first limit is known, and its tree isn't.

**The ends that are left have a simple form.** The search can be over right here or not. And if it can go on, there is one first later end, and every end after that one is possible, too. `possible` computes both. It is exact: for each end that it allows there is a tree with these replies and this end, and for each other end there is none.

| Seen, with the first limit 3 | Over here? | First later end |
| --- | --- | --- |
| nothing | no | after 1 transition, and then not before 3 |
| an answer | yes | none. The search is over |
| no answer | yes | 2 transitions later |

- **No search is over after exactly two transitions,** whatever its first limit is. The first one opens a choice, and then two sides are left.
- **Such gaps come later, too.** With the first limit 2 and the replies no no no yes no yes yes, the search is over now, or not before three more transitions.
- **Most lists of replies come from no search at all.** Of the 1,275 lists in section 5 these are 923.

**For the replay credit** the status isn't needed. If the replies leave only the end here, the search is over, and the credit is that for its end. If they leave a later one, CA36M's credit without an end is the least. If no search gives these replies, there is no credit. This is CA36M's open case: after an answer at once it planned 5 for three pages, and 1 is enough.

**A stated end** is either refused as impossible, or gets a credit that is the least for all trees with that end. That doesn't make a guess right. A possible end that is wrong can give too little: 3 where the search needs 7 (section 4). Only an end that was observed is safe to plan with.

## 2. How it works

`CA37M.Places` has the part that runs. Of a search it keeps only its places: the limits of the subtrees of this round, and how many wait for the next one.

A transition without an answer has at most three ways to go on. The subtree at the front was a failure, or a choice that was made before, or a new choice, which is opened or has to wait. An answer has one way. If only waiting subtrees are left, a new round begins.

`reached` lists all places after the replies seen, each once. From places with n subtrees and w that wait, the end is at least n transitions away, and 2w + 1 more if w isn't 0. Any longer way is possible, since a choice that was made before can be met as often as one likes.

`credit` and `credit-to` use this with CA36M's `reserve`, without and with a stated end.

## 3. What is proved

For every first limit, all replies, and all trees with any kind of answers.

| Statement | Name |
| --- | --- |
| If a tree gives these replies and its search ends r transitions later, `can-end` allows r | `Fits.complete` |
| If `can-end` allows r, there is such a tree. It is computed by the proof | `sound` |
| If it refuses r, there is none | `refuted` |
| After a later end that is possible, all others are | `any-later` |
| After n transitions there are at most 2 · 3ⁿ⁻¹ places to look at. So a refutation is a finite search | `Runs.few` |
| Replies that nobody kept can be taken as silent. That excludes no end that is possible | `hidden`, `silence-hides` |
| `credit` is enough for each tree with these replies, some tree needs all of it, and there is none exactly if there is no tree | `credit-safe`, `credit-least`, `credit-none` |
| The same with a stated end | `credit-to-safe`, `credit-to-least`, `credit-to-none` |
| To know the end never costs more | `to-an-end` |
| At the desk that declines, all pages come with `credit`, for every client of Saved, all stores and all ways to write | `Desk.all-come` |

`sound` and the two `least` need one answer of the right type, for the places in which the trace has one. `Desk.all-come` has CA35M's other premises: commands, new transitions, and room.

The statements are about CA36M's own `shown`, `needs` and `all-of-it`. `Searches` ties the places to the search itself, in both directions. A tree is made from the end backwards, with `CA36M.Same.back`.

**Not proved:** time, live data, a closed formula for the first later end, and how large a gap can be.

## 4. Small cases

All numbers are written by hand in `Controls`. Three pages want one answer within 4 each.

| First limit | Seen | Over here | First later end |
| ---: | --- | --- | --- |
| 0 | no | yes | 3. The choice waits for a new round first |
| 0 | no no no | no | 1 |
| 1 | no yes yes | yes | none. Both sides are used |
| 1 | no no yes yes | yes | none |
| 2 | no no yes yes | yes | 1. Here there can be a third subtree |
| 1 | no yes yes yes | no search | |
| 0 | no yes | no search | |

- **Trees from the proof:** for the end after 1 a failure, after 3 a choice with two failures, and after 4 the same with a choice that was made before. For no yes yes it is a choice with two answers (`the-trees`, `two-answers`).
- **Over without being told:** after an answer at once the credit is 1, where CA36M's `reserve` without an end says 5. From T = 1, with one more page, it is 4 against 8 (`over-at-once`, `over-later`).
- **An end that no search has:** `reserve` gives 2 for it, and `credit-to` gives none (`no-such-end`).
- **A guess that is possible and wrong:** after one silent transition an end after 3 is possible, and the credit for it is 3. The tree `longer` gives the same reply, ends after 7 and needs 7. Without a guess the credit is 8 (`wrong-guess`).

**Checks that must fail,** each with an accepted neighbour in the same file: `TwoEnds`, an end after two transitions. `NoGap`, an end right behind the seven replies above. `LessThanLeast`, the credit of a search that is over for one that isn't.

No closed proof here is slow: all of `Controls` takes less than 8 s with its imports built. No other module of the step imports it. It is one of the roots in `agda/ca37m/roots.txt` and in the inventory. In a copy with one number changed, `caf2/run.sh roots` stopped there: `3 != 2`.

## 5. The compiled client

The model in `run.py check` searches real trees, with the decisions of each path. It decides what a subtree is only when the search comes to it, so all searches of up to 11 transitions are tried. It has no notion of places, and no rule for ends or credits. No proof is compiled in.

- **96,810 searches** with five first limits, and 3,308 different replies. For each of 1,275 lists of up to 7 replies the client allows just the ends that some search has, up to 11 in all.
- **300 of these trees and 360 larger ones,** of up to 89 transitions, go through the compiled search itself. It gives the replies and ends that the model says. The client allows these ends after each of 4,077 beginnings.
- **2,465 credits** are the most that any of the searches needs, with a stated end and without. There is none exactly where there is no search.
- **GHC's count** of places from which the client goes on agrees with the number of different places that the model reaches, in seven cases. No place is used twice.

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 3 ms (3 to 5). No run was stopped by a limit. All samples are in [`agda/ca37m/recorded/`](../../agda/ca37m/recorded).

| First limit | Answers | Replies seen | Places at the end | Median ms (range) | MB | Most live MB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 0 | none | 18 | 51 | 3 (3 to 5) | 0.2 | 0.05 |
| 0 | none | 40 | 289 | 10 (9 to 15) | 1.1 | 0.10 |
| 0 | none | 80 | 1,281 | 163 (161 to 227) | 8.9 | 0.32 |
| 3 | none | 18 | 116 | 4 (4 to 4) | 0.3 | 0.05 |
| 20 | none | 14 | 1,596 | 49 (48 to 63) | 1.1 | 0.29 |
| 20 | none | 18 | 10,945 | 2,269 (2,133 to 3,535) | 7.7 | 2.09 |
| 20 | every fourth | 18 | 869 | 18 (17 to 25) | 0.6 | 0.12 |

MB are allocated. The most live data is from a separate run in which every collection is a complete one (`-G1`).

**The first limit decides.** With a small one the number of places grows slowly. With one as large as the number of replies it more than doubles every two transitions. The time grows faster still, because each new place is compared with those that are already there.

## 6. Limits

- Long beginnings with a large first limit are out of reach, as above. For a text at a large T, `hidden` allows to take what came before as silent, but that is as many entries.
- The replies must be of one query with one first limit, and from its beginning. Nothing here checks that someone's replies are right, unless no search gives them.
- The theorem allows any tree. A caller that knows more about its query might exclude more ends.
- One compiler. The model tries only first limits 0, 1, 2, 3 and 7.

## 7. Recommendation

1. Plan with an end only if the status said that the search is over. A possible end isn't a proof of anything.
2. Where a caller has the replies from the beginning and no status, `credit` finds the cases in which the search must be over. The status says the same for nothing, so keep it instead.
3. Use `can-end` as a check of recorded data: most wrong lists of replies are ones that no search gives.
4. Nothing in Saved is changed, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca37m/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base d9903a84b871aaf2d4d1d959928b16f54725d6b1`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca37m/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=d9903a84b871aaf2d4d1d959928b16f54725d6b1 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
