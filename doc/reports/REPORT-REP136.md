# Report: step REP136 (seven triples that agree and come from no three words)

28 December 2026 · Claude for Timothy Barbour · Brief REP136 of the work packages after #1258 (`TASK-LEAN-AFTER-1258.md`, #1314) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (`main` with #1312) · Lean 4.36.0 · New module `Cleap/Bridge/REP136Swaps.lean` · Tests `Cleap/Tests/REP136Triples.lean` · Trace [REP136](../trace/REP136.md)

## 1. Answer

**The review's counterexample is right, and Lean proves it.** The seven triples agree on all 21 overlaps, each word as often. They come from no three words, and from no other number of words. So step [REP82](REPORT-REP82.md)'s lemma for two words has no direct counterpart for three.

| Question of the brief | Answer | Status |
| --- | --- | --- |
| Compatibility for all double deletions | all 21 overlaps | proved by a theorem (`triples_agree`), and computed one by one (`triples_overlaps`) |
| No three global words | none, whatever the number of words | proved (`triples_none`) |
| | not even one word has all its parts in the triples | proved from four of the seven parts (`triples_word`) |
| Where field presence enters | in the construction, not in the proof of impossibility | section 3 |
| A compatible example with repeated words that does glue | `again` | proved |
| A corrupted overlap | `spoilt`: exactly the overlaps of `0` with `1`, `2`, `3` and `4` fail | proved |

**Axioms:** `propext` and `Quot.sound` at most, pinned.

**This says nothing about tables.** The triples are not claimed to be the spare tails of any cover. The review proposes a proof that they can't be, which is the subject of REP137 to REP139.

## 2. The construction in general

Take a word, and for each pair of a list a second word that has only this pair turned round. Erase a field, and take the first word out once.

* **Taking words out keeps the agreement** (`less_parts`). That holds for any words, because both orders of erasing give the same.
* **It can be done exactly if the pairs have every field** (`cover_iff`). Erasing the field `m` turns a second word into the first one only if `m` is in its pair (`copy_iff`).
* **No words have these parts** (`swaps_none`). Each pair is turned in one of the words. No word has two turned pairs, because the two can be seen together after some deletion. So there are as many words as pairs, and that is one too many.

| Pairs | Words wanted | Fields | Result |
| --- | --- | --- | --- |
| 2 | 1 | 4 | one word does fit: no field is left to see both pairs together (`four_glues`) |
| 3 | 2 | 6 | no words (`six_example`). **This is step REP82's own example for six fields** (`six_is`) |
| 4 | 3 | 7 | no words: the review's choice of pairs, and the two others there are (`others`) |
| 4 | 3 | 8 | no words (`eight`) |
| 4 | 3 | 9 | the construction ends: four pairs have eight fields at most (`cover_length`, `nine`) |

So eight fields don't help three words either. Whether nine are enough for any triples that agree is open. The review's argument about classes suggests it, and this step doesn't prove it.

## 3. Where the presence of a field enters

1. **In taking the first word out.** Each field must be in the first word (`cover_present`). `absent` shows what happens otherwise: erasing a field that isn't there changes no word, so there is no copy to take out.
2. **Not in the proof that no words fit.** The review argues that every global word has every field, and then counts the comparisons that are reversed. The proof here asks for "both fields, in the other order". A field that isn't there gives the answer no, so it can't help. The first half of the review's argument isn't needed.
3. **In any construction of words from answers.** The words `[3]` and `[]` give the same answer about the order of any two fields, and their parts differ (`presence`). So REP137 and REP138 need the questions about presence as well.

## 4. Controls

* **Repeated words** (`again`): two of three words are equal, and the third differs in the order of `0` and `1`. The parts are given in another order for every second field. They agree, and they come from these words. Without `0` and without `1` all three are the same.
* **Multiplicity** (`again_spoilt`): with the other word twice, the same words are there, but not as often, and an overlap fails.
* **One word changed** (`spoilt`): the overlaps of `0` with `5` and with `6` still agree, because the two words differ only in the order of these. The other four fail.
* **A second program.** `scripts/rep136/swaps.py` shares no code with Lean. It checks the overlaps and goes through all 13,700 words for seven fields and all 109,601 for eight. None fits everywhere. For seven fields the best word fits six of the seven parts, for eight fields also six.

## 5. First unmet obligation

**A condition under which three words do exist.** REP137 and REP138 have it as their task: at most three classes of questions. From this step they can use `Parts` and `Glues` as the wording, and `triples` as the control with four classes.

I recommend no change to a procedure, command or default.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP136Triples
python3 scripts/rep136/swaps.py             one second
```

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
