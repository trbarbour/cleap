# Report: step M81 (the weakest equation that fixes the whole message)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M81 (PR 811) · base: main with steps M65 (PR 794) and M67 (PR 804), Lean 4.36.0 · module: `Cleap/Bridge/M81Shown.lean` · tests: `Cleap/Tests/M81Tests.lean` · trace: `doc/trace/M81.md` · the protocol was fixed before the comparison, in `scripts/m81/PROTOCOL.md`

@HEAD@

A study: no table and no command changes. Tim holds the adoption of step M65's equation until this is read (section 6).

## 1. The weakest equality

`#logic_neg_show` displays a reply. Step M65 made all of it one record: the round, the rules' names, the cuts, the status, the detail and the rule left out.

- **The message is a function of the record.** `valueText` and `anyText` are ordinary functions, and `value_factors`, `any_factors` say that they read everything except the number of the round.
- **The weakest equality** that keeps the message for all names, and each claim, is `SameShown`. Equality of all fields but the round implies it (`same_of_view`). Of the record, only the round can be left out safely: `round_unseen` has two different records that show the same.
- **I didn't prove that no field can be simplified further.** For three fields `M81Tests` has two records that differ only there and show different messages: the rule left out, the detail, the cuts.

## 2. The message doesn't factor through `core`

`core` is step M65's faster equation. It says nothing about a rule beside the table that would have answered.

`core_hides` proves the gap: a record that names such a rule has the same core as one that hides it, and they claim different things. `no_factor` says it for the text: no function of the core gives the message. So `core` alone can't be enough, however it is confirmed.

This matters for three of the 216 client requests. With `core`, a record that hides their rule is accepted.

## 3. `core` and a little evidence are enough

What is missing is one fact: no rule beside the table answers. `exact` gets it by repeating the search for such a rule in the kernel, and that costs up to 0.7 s. Three cheaper ways give the same fact:

| Case | What the kernel checks beside `core` | Client requests |
| --- | --- | --- |
| The status is an answer | nothing. No rule is looked for then | 187 |
| No rule is left out, and fractions satisfy the guards | the fractions. They stand for the search for a sum (step M67). The rule for parities is run | 18 |
| No rule is left out, but no fractions exist | the search, once, in the kernel only | 8 |
| A rule is left out | the whole record, as in `exact` | 3 |

**`value_exact` and `any_exact`: from `core` and the evidence follows the equation with the whole reply**, the same as in `exact`. So nothing is left open. I call this way `shown`.

The third case is rare: the search for a sum misses some systems that have no solution.

**There is no fallback to running the search as a program.** The fractions are found by an ordinary program, and the kernel checks them.

## 4. Controls

Each of the 216 client requests, with one part of its record changed, and with the evidence for the right record:

| Changed | Refused |
| --- | ---: |
| the rule left out: hidden, or another one named | 219 of 219 |
| the cuts | 216 of 216 |
| the status, the value | 293 of 293 |
| the source of a result, which holds the witnesses | 179 of 179 |
| the detail, or no detail | 322 of 322 |
| another explanation that is also true, or none | 926 of 926 |
| **All** | **2,155 of 2,155** |

Every unchanged record is accepted. `core` alone accepts the three records that hide a rule.

## 5. Times

@TIMES@

## 6. For Tim to decide

@DECIDE@

## 7. Checks

| What the brief asks | Evidence |
| --- | --- |
| The weakest equality | section 1 |
| A factorisation through the core projection | section 2: there is none, proved |
| Left-out rules, two valid reasons, changed cuts, swapped witnesses | section 4 |
| The smallest proved projection against exact and current readers, M65's gate | section 5 |
| All 19 difficult cases, failures counted apart | section 5 |
| No interpreter fallback | section 3 |

**Commands:** `scripts/m81/run.sh DIR`, about two hours. **Raw data:** the `.tsv` files and `summary.txt` in `scripts/m81`.

**Machine:** a cloud container with 4 processors and 15 GB, Intel Xeon at 2.60 GHz, doing nothing else during the timing.

**Assumptions:** none beyond the theorems' own. **Axioms:** `propext` and `Quot.sound` at most. **Trusted:** Lean's kernel, `Meta`'s reading only for what is proposed, and the clock.

**First failure:** @FIRST@

**Open:** @OPEN@
