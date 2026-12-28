# Report: step REP131 (extra lists of six and of four fields)

28 December 2026 · Claude for Timothy Barbour · Brief REP131 in `doc/TASK-LEAN-AFTER-1201.md` (PR 1258) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` (`main` with #1257), with step REP126 (PR 1273) · Lean 4.36.0 · New module `Cleap/Bridge/REP131Steps.lean` · Tests `Cleap/Tests/REP131{Data,Search,Pairs}.lean` · Scripts `scripts/rep131/{claims.txt,pairs.py}` · Trace [REP131](../trace/REP131.md)

## 1. Answer

**All pairs of the largest family are excluded in the kernel, and that is cheap.** The brief asked for one of 126 pairs and an estimate for the others. No table for seven fields lacks two lists with six and four fields and three common ones, if the first is one of the 21 lists that step REP121 prints (`no_pair`). These are 168 pairs up to the mirror image. Step REP119 would leave 126 of them, but its condition isn't needed.

* **126 of the 168 pairs cost nothing.** The claims that the kernel has checked for step REP126 refute them (`before`).
* **The other 42 take 6,089 numbers**, in four theorems. The module takes a minute and 4.7 GB.

**The premise stays visible.** That the 21 lists are all is the solver's answer, and step REP128 is to prove it. `Printed` says it in Lean. With it, seven fields can't have two extra lists of sizes 6 and 4 (`no_six_four`), and three of the seven sizes of step REP117 are left (`sizes_left`). `no_pair` doesn't need it.

The bounds stay at 6,398 and 6,433 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The pairs

Let `p` have six fields and `q` four, one of which `p` hasn't. The part without that field lacks only `p`, so `p` has one of the 21 printed forms there. The part without a field that only `p` has lacks only `q`, so `q` is `3210`, `4321` or `5432` there (step REP121, proved). `inputs` makes all such pairs from the printed lists: 336, or 168 and their mirror images. `scripts/rep131/pairs.py` makes them again from the definitions, reading the lists from the report, and agrees on both numbers.

## 3. Parts that use each other's words

Step REP126 refutes a pair with a word that one part must have and another can't have. For 42 pairs this needs claims about a part without a list of six fields, and those are long. The first set of claims for all pairs had 40,602 numbers.

**Steps** (`leads_sound`). A word that one part must have, or can't have, is known in every other part too. So the next claim may assume it. A *way* is a list of such steps, and at its end a part that is impossible. Each claim then has some more known words, and its certificate is much shorter.

| Claim about a part, with known words | Numbers | For |
| --- | ---: | --- |
| lacks one of 19 lists of six fields: impossible | 1,749 | 19 pairs |
| lacks `210543`: impossible | 1,567 | 1 pair |
| lacks `012345`: impossible, and a word for it | 1,676 | 1 pair |
| lacks nothing: impossible | 186 | 21 pairs |
| three words that a part without `3210` can't have, one for a part that lacks nothing | 890 | the first 21 pairs |

**The last list hardly matters.** One certificate is about all 19 lists, since the demands that an absent list serves are left out of the search. If `q` is `3210` and `p` has no field at the place 0, no part that lacks `p` is needed at all. So these 21 pairs, and all others like them, are refuted whatever `p` is.

**Six ways are enough for the 336 pairs**, and each is needed (`each_needed`).

## 4. Easy and hard pairs

| | Example | Numbers | Kernel |
| --- | --- | ---: | --- |
| Easy | `012346`, `5432` | 0 | claims of step REP126 |
| Middle | `123456`, `3210` | 186 | about a second, after the fixed cost |
| Hard | `012456`, `3210` | 2,566 | about 15 seconds |

A number of a certificate takes the kernel about 6 ms. Each theorem takes about 4 seconds more. A trace can be replayed alone: it is a list of demands, and the check knows nothing about the search.

`012456`, `3210` is hard because no two of its parts disagree about a single word that follows without other parts. One step with a word from other parts is needed.

## 5. What the other pairs would cost

This section is **an estimate from the program that finds certificates, and no theorem**. Of step REP121's 310 pairs, 18 are excluded by step REP126 and 168 here. That leaves 124: 15 of sizes 5, 4 with two common fields, 60 with three, and 49 of sizes 5, 5.

* The claims that exist refute 73 of them.
* For each of the other 51 the program finds a refutation of a single part, with 1 to 1,873 numbers. Without any sharing these are 33,361 numbers, so four minutes of processor time or less.

**So the pairs are no obstacle any more.** With the lists of five and six fields complete (steps REP127 and REP128) and these 124 pairs, 1,959 tails would be impossible for seven fields, and 6,399 orders the lower bound. A follow-up package takes the 124 pairs.

## 6. Controls

* `counts`: 336 pairs, 252 of which go with step REP119, and with each pair its mirror image.
* `each_needed`: without any of the six ways some pair is left.
* `lost`: a certificate without its last step is refused.
* `no_start`: so are the ways without their first steps.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP131Pairs                                          # two to three minutes, after step REP126
python3 scripts/rep131/pairs.py                                             # the pairs again, without Lean
rustc --edition 2021 -O -o /tmp/certificate126 scripts/rep126/certificate.rs
/tmp/certificate126 scripts/rep131/claims.txt 5 > /tmp/claims.lean          # the claims and certificates again
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
