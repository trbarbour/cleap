# Report: step G9 (a dependent binding; a readable theorem for two witnesses)

20 December 2026 · brief: `doc/TASK-G9.md` · design: `doc/DESIGN.md` D34, D41, Q26 (not edited) · plan: Fable's ruling on G9 (no escalation) · trace: `doc/trace/G9.md` (TRACE G9)

**Status: G9.1 and G9.5 done (this PR). G9.2, G9.3 and G9.4 follow in the next PR.** Axioms: every generated and hand theorem of the step at most `propext`, `Quot.sound` (pinned).

## 1. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| D1, C1 | Done. On the joint route, two or more leading private binders give the nested existential in binding order. A private number contributes one number binder; a private pair contributes **one** binder of two numbers, shared by all its projections. Each binder is peeled at the source level (`sread_free_nat`, `sread_free_pair`), and the deterministic body is read once (`sread_det`). U3's elimination laws are applied only with one private unknown, so with two or more the nested form is the readable theorem. G8's `two` now has `two.graph_iff : … ↔ ∃ y, ∃ z, p₁ ≤ y + z ∧ v = (y, z)`, and its claims are read through it (`two.soundAtRead`, `two.coversAtRead`). | `Cleap/Bridge/GraphRead.lean`, `Cleap/Bridge/GraphGen.lean` (`emitGraphIffNested`), `Cleap/Bridge/G9Read.lean` |
| T3 | Done: `t3q` reads a private pair as `p.1` twice beside a private number. The theorem has three existential numbers, `p₁ p₂` (the pair's) then `y`. A result with two different fields is excluded. | `G9Read` |
| Registration, rollback | Done on the nested path (`regN`). | `G9Read` |
| Moved pins | The `#logic_graph` messages of G7's and G8's two-binder queries replace the joint-form label with `graph_iff`. G8's `#logic_graph_sound`/`#logic_graph_covers` messages for `two` add the read claims. No statement moved. | `G7Tests`, `G8Privs`, `G8Client` |
| D8, C5 | Done. The owner's documentation of the open projection says what is claimed: total results only. An undefined pair and the pair of two undefined fields are not claimed interchangeable. `c5_separates`: the source's order separates them, since the variable derives `(⊥, ⊥)` at one and not at the other. | `Cleap/Std/ProdProj.lean`, `Cleap/Bridge/G9Observe.lean` |
| G9.2, G9.3, G9.4 | Next PR. | — |

## 2. Findings

**F1. The nested route is the joint route's only.** The numbers route (`#logic_graph q public x y` with number inputs) still reads at most one private unknown. Its refusal is pinned in E10's T1 (`relW`), whose mutant test declares `relW.graph_iff` by hand, and in U2's and M1's tests. Moving that route as well would change three other steps' fixtures, so it is left for when a query needs it. This is a small, reversible choice.

**F2. Disagreement with the brief on C5.** The brief's "a context that inspects the outer constructor" does not exist in `Tm`. No term former inspects a pair's constructor: `fst`/`snd` are lazy (both partial values project to only `⊥`, `fst_bot_iff`, `fst_pairBot_iff`), `=:=` needs a total value, and `atom`/`checked` read numbers. The one context that would inspect it, a strict pair `match`, is refused by `source%` (`gSwap`, pinned in `Cleap/Bridge/P11Surface.lean`). So C5 is stated with the order itself, the observation being the value (Fable's ruling 4).

**F3. What a partial public observation would have to state.** A relation on partial values that the source's contexts respect. With the present `Tm`, we conjecture that `⊥` and `(⊥, ⊥)` are indistinguishable at every **total** observation (an induction on `Derives` with a relation swapping the two at pair positions). This is not proved. If a strict pair `match` is ever added to `Tm`, the conjecture fails, and G8's F3 (the target identifies `⊥` with `(⊥, ⊥)`) becomes a real divergence that a partial public observation would have to address.

## 3. Proposals

- **P1 (F1).** Nested existentials on the numbers route, when a query needs them; E10's T1 would then need a different query for its mutant.
