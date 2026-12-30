# Report: step REP173 (three permutations and one short word)

30 December 2026 · Claude for Timothy Barbour · Brief REP173 of the work packages after #1440 (`TASK-LEAN-AFTER-1440.md`, #1508) · Base: `9af8c3685439b64c221a5cb0a1358998bd9e1d58` (`main` with #1504) · Lean 4.36.0 · Module `Cleap/Bridge/REP173Lone.lean` · Tests `Cleap/Tests/REP173Four.lean`, `REP173Certs.lean`, `REP173Empty.lean` · Program `scripts/rep173/` · Trace [REP173](../trace/REP173.md)

## 1. Answer

**A contradiction: no table for seven fields has this pattern.** The pattern is that in each view one surplus word lacks two or more of the other fields, and all other surplus words have all of them.

The theorem says more than the brief asks (`no_split`, `tables`):

* There may be any number of full words, not only three. So it holds for tables of any size.
* No premise says that tails can't be left out.
* The short words of the seven views needn't be given as one word. That they are one is proved (`Split.single`).

So for 1,961 tails the case of three permutations and one short word is gone, with the empty and the nonempty short word.

**Axioms:** `propext` and `Quot.sound` at most.

## 2. The restriction to faces

The brief asks to justify this first. Let `s` be the short word. `P m` are the surplus words of the view without `m`. All but one of them have every field besides `m`.

* **`x` is in `s`** (`Single.tight`): all surplus words of the other views have `x`. So the tails without `x` give each demand of the other six fields once: a tight table.
* **`x` isn't in `s`** (`Single.face`): only the short word lacks `x`. So on the face without `x` the word `s` is the surplus, and nothing else is.

Both count equal words as often as they come.

## 3. The cases

| The short word | Why it is impossible | Lean |
| --- | --- | --- |
| is a tail, and not the only empty one | without it all seven faces are tight, and four is the most (step REP94) | `not_tail` |
| is empty | all seven faces are tables without the empty tail, and four of those never agree (step REP111) | `not_empty` |
| is no tail and has up to 3 fields | an absent word that is the only surplus of a face has 4 or more (step REP95) | `four_least` |
| is no tail and has 5 fields or more | each of its fields has a tight face, and four is the most (step REP94) | `not_absent` |
| is no tail and has 4 fields | see below | `no_face` |

**Four fields.** With names `0` to `6`, step REP94 gives all tails that lack one of the four fields. They are those of `early` (fields 1 to 4) or `late` (2 to 5). By step REP121 `s` has its fields backwards, and `word_is` reads off that it is `4321` or `5432`. Then one of the other three faces has no table: the one without 5 for `early`, and the one without 1 for `late`. For each the kernel goes through all 360 choices of two tails for the six demands of `s`.

## 4. The program

`scripts/rep173/faces.py` shares no code with Lean.

* `--certificates` writes the numbers of `REP173Certs.lean`: 456 steps for `early` and 464 for `late`, at most 25 and 34 for one start.
* `--solve` asks a solver about all 24 orders of the four fields and all three other faces, for both kinds. **Only two of the 144 have a table**: `4321` on the face without 0 (`early`), and `5432` on the face without 6 (`late`). So one further face is enough for the proof, but not every face is. This table is the program's, and the proof doesn't use it.

## 5. Examples and controls

* `views_fit`: step REP136's views with an empty word added to each. They have the pattern, and any two agree. So agreement of the views doesn't exclude it, and only the table does.
* `tables`: an importing client, for tables over `Fin 7` of any size.
* `no_glued`: the same for words that are glued already.
* The two faces of section 4 that have a table are a control for the finite check.

## 6. First unmet obligation

The theorem is about one short word. **With two short words or more** a face can have two surplus words, and neither step REP95 nor the certificates apply. The other patterns of four surplus words belong to REP175.

`no_split` reads the pattern off the views, so it needs a word that lacks two fields besides the view's. If the word is known (`no_single`, `no_glued`), it may lack any number of fields.

**Recommendation.** REP175 can drop the pattern of one short and three full words by `no_glued`, or before gluing by `no_split`. No change to a procedure, command or default is proposed. The bounds for seven fields stay at 6,400 to 6,427.

## 7. Limits

* Seven fields. Steps REP94 and REP111 are about seven, and the certificates too.
* **Trust.** As in the earlier steps: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP173Four                    a minute, most of it for the certificates
python3 scripts/rep173/faces.py --certificates early   a second or two
python3 scripts/rep173/faces.py --solve                half a minute, needs python-sat
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
