# Report: step REP187 (compress the 558 checks)

30 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1508.md](../TASK-LEAN-AFTER-1508.md), REP187 (PR 1570) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Lean 4.36.0 · Modules `Cleap/Bridge/REP187Lanes.lean`, `Cleap/Tests/REP187Weights.lean`, `REP187First.lean`, `REP187Rest.lean`, `REP187Five.lean` · Trace [REP187](../trace/REP187.md)

## 1. Answer

**One walk can check all 558 cases.** Step REP176 walked through all 13,700 tails once for each case, at 43 s and 6.1 GB a case, which makes 6.7 hours. The time goes into finding the demands of each tail, and these are the same in every case. So each demand now has one large number with a lane of 48 bits for each case, and one addition adds all lanes.

* **Five cases are proved this way** (`five`): the four of step REP176, and a held-out one of the 558 with 56 named tails, which gives 1,059 tails in the region. The four together give the bound of 1,055 for the region again (`region`).
* **The walk takes the same time with 560 lanes as with five.** I estimate a full replay at about half an hour instead of 6.7 hours, with at most 5 GB. This is an estimate: the 558 vectors of weights were not made again.
* **The source does not get smaller.** 558 cases need about 31 MB of weights, against 33 MB before. This part of the goal is missed.
* Sharing one vector of weights, the first idea of the brief, fails (section 3).

The proved bound for the region stays at 1,055. The 1,059 is still a result of a program only, except in the held-out case. The bounds stay at 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statements

```lean
theorem pass_sound (h : pass usual n [] (start N xs) E = k + 1) (hx : xs.Nodup) (hn : xs.length ≤ n)
    (hc : ∀ i, lane i usual ≤ c) (few : c * xs.length * (onward n xs []).length < Wide) (i : Nat) :
    (∀ w, w.Nodup → (∀ x ∈ w, x ∈ xs) → load (weightOf N i) xs w ≤ lane i (mask usual E w)) ∧ lane i k ≤ total (weightOf N i) xs
theorem held_out : Bound (case 4) 1988
theorem region (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) : 1984 ≤ ws.length
```

`Bound c n` says: a full list that has the 929 frozen tails and those of `c.stay`, and none of `c.omit_`, has `n` tails or more. So the hypotheses on missing tails are explicit in each case.

A load is allowed if its number has no bit outside of a mask. A lane of the mask has 16 ones as usual, none for a tail that the case has, and 48 for a tail that it leaves out. So the comparison is also one operation for all cases.

## 3. The first trial, which failed

The plan was committed first: check one vector over all tails, and for each case only the tails whose demands got a larger weight. The four known cases needed 940 to 1,924 increases, and 5,315 to 8,440 of the 13,700 tails had to be looked at. A second program with a price for each change brought the best case to 532 increases and 3,166 tails. The threshold was a fifth, 2,740 tails, and a deep case has to gain five tails where these gain one. So I dropped this idea and committed a second plan, for lanes.

## 4. Cost

Measured in the kernel, one Lean process, 4 cores with no more than two processes at a time.

| Item | Value |
| --- | --- |
| Step REP176, one case | 43 s, 6.1 GB, 60 KB of source |
| The walk with five cases, seven proofs | 144 s in two modules, 4.8 GB, slowest proof about 20 s |
| Its part 3 with 5, 20, 80, 240 and 560 lanes | 23.0, 20.4, 21.0, 21.4 and 22.7 s with the start of Lean; 4.6 to 4.8 GB |
| The rest of a case, from the shared walk | 2 to 3 s |
| Once for all cases | 25 s, with the controls |
| Reading a tenth of the source of 558 cases | 10 s, 1.8 GB (made-up weights; 100 s for all of it, if it is in ten modules) |

**Full replay, estimated.** Reading 100 s, the walk 160 s, 558 times 2 to 3 s for the cases: 25 to 35 minutes. The lanes were the five cases repeated, with masks for 56 tails. The 558 cases name 249 different tails, which makes each case's own step longer; 3 s allows for that by a guess.

**Against the plan.** Success was a fifth of the time and a fifth of the source for the held-out case. With five cases it has 31 s, a fifth of the walk and its own step, so this small sample misses the time as well; from about 23 cases on it is met. The source is missed at any number, because each case keeps its own 13,699 weights of 16 bits, of which about 5,500 to 6,700 aren't 0.

**34 of the 558 cases** have a value of less than 1,058.05, the lowest 1,058.0009. Rounding down to 16 bits loses about that much, so these need more bits, or need to be split further. A full replay has to settle this first.

**A trap.** The kernel finds a large number again by its last 64 bits. With weights that are 0 in the first lane, the walk did not end within minutes. The lane 0 now holds noise.

## 5. Controls

* `wrong_weight`: one weight of the first case is larger by 4 of 65,535, and the walk refuses. The other lanes are unchanged.
* `left_out`: without the third case, a list is in none of the others. So the join needs each case.

## 6. Commands

```
lake build --wfail Cleap.Tests.REP187Five
python3 scripts/rep187/share.py known LIST OTHER          # the first trial
python3 scripts/rep187/share.py lean LIST OTHER CASES     # the weights, and the parts of the walk
python3 scripts/rep187/share.py many 112 FILE             # part 3 with 560 cases, for timing
```

`LIST`, `OTHER` and `CASES` are the files of step REP176's script.

## 7. First unmet obligation

The other 554 cases. They need their weights again (about four hours of three to four cores in step REP176, which kept only the tree), more bits for the 34 close ones, and a decision whether 31 MB of weights may be in the repository. I advise against putting them there: Tim's rule is not to store derived files, and the gain is a bound of 1,988 for this one region.
