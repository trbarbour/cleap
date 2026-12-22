# Report: step G13 (claims from the closed rule, a field that fixes an unknown, a choice after `free`)

22 December 2026 · brief: `doc/TASK-G13.md` · design: `doc/DESIGN.md` D34, D41 (not edited) · trace: `doc/trace/G13.md`

**Status: all three parts done, in one pull request. 28 of the 40 kinds have everything, as the brief expected (T1).** Axioms: at most `propext`, `Quot.sound`. No `sorry`.

## 1. For step M7: the maximum of two unknowns (T7)

For `let a := free; let b := free; (atom!(b ≤ a) &> a) <|> (atom!(a ≤ b) &> b)`:

```
maxF.graph_iff : ∀ v : Val .nat, selGraph maxF.sel maxF.body () v ↔
  ∃ a b : Nat, (b ≤ a ∧ v = Val.ofNat a) ∨ (a ≤ b ∧ v = Val.ofNat b)
```

`maxF_iff` proves from it that the number `n` is a result exactly when `∃ a b, n = max a b`. With a public input the statement is on numbers. Step M4's `maxLo`, whose graph was refused, now has: `∃ y, y ≤ hi ∧ (lo ≤ y ∧ v = y ∨ y ≤ lo ∧ v = lo)`.

## 2. The table (T1)

22 kinds had everything, and 28 have now. The representatives are unchanged. The six that moved are pairs:

| Input | Private binding | Guard | Gained | By |
| --- | --- | --- | --- | --- |
| closed | `free` | none | claims, point | G13.1, G13.2 |
| closed | `free` | guard | point | G13.2 |
| public | none | none | claims | G13.1 |
| public | `free` | none | claims, point | G13.1, G13.2 |
| public | `free` | guard | point | G13.2 |
| public | always failing | none | claims | G13.1 |

What each of the other twelve lacks:

| Input | Result | Private binding | Guard | Lacks |
| --- | --- | --- | --- | --- |
| closed | number | none | none | claims: no generated goodness, typing or discovery evidence for a closed program without a guard or an unknown |
| closed | number | deterministic | none | claims: the same |
| closed | number | always failing | none | claims: the same |
| public | number | `free` | none | pairing alone: a side condition isn't `rfl` (the representative doesn't read its input) |
| public | number | choice | none | pairing alone: the same |
| closed | pair | none | none | everything: neither pairing rule reads a numeral in a field (`succ`, `zero`) |
| closed | pair | none | guard | everything: the guard is an atom over no variable, and the pair rule wants one on a projection |
| closed | pair | deterministic | none | everything: a shared `succ` of a numeral; the joint route reads `succ^k` of an unknown |
| closed | pair | deterministic | guard | everything: the same, beside a guard |
| closed | pair | choice | guard | everything: the program chooses before it makes the pair |
| closed | pair | always failing | none | everything: the body reads a `failed` binding, which the joint route doesn't |
| closed | pair | always failing | guard | everything: the program simplifies to `fail` at its root, neither a pair nor a guarded pair |

For the seven pairs, the work that remains starts in the pairing, not in the graph, the claims or the point.

## 3. G13.1: claims from the closed rule

- `#logic_derive_claims` reads the theorem in the query's `source` slot, rebuilds its statement from the query, and compares by definitional equality (Y1). From a binding statement it derives the joint one through `SourceLevel.joint_of_noGuard`, emits it as `q.sourceA`, and goes on with the ordinary assembler (H1). `source` stays the registered theorem (Y2).
- The refusals differ (Y3): no source theorem; one that isn't the query's; one that is right, whose program may post an atom; one that is right, whose program depends on the fuel.
- **A theorem proved by hand serves too.** `positive`, `cyclic` and `u6q`, whose binding source theorems are hand-written, now get full claims.
- Registration already refuses another query's theorem. T3 puts one in the slot behind registration's back, so that the second check is seen to work.

## 4. G13.2: a field that fixes an unknown

- For each alternative of the graph, the equations of the result's fields give the unknowns, then the shared choices, then equations among the guards. Everything else is checked at those numbers, by a proof that the kernel checks.
- An excluded point is answered with the failing field or guard for each alternative. A member is answered with its unknowns and the field that gave each.
- Why a line fails is one of a list of reasons, by type (`Solve.Reason`), as step G12 has it for the refusals. Every function of the procedure is total, with fuel; running out of it is an error, never an answer.
- **T4**: the mutant that skips the guards claims `(2, 1)` for a query whose first field is at most its second, and its proof is refused. The retry without it excludes the point.
- **What isn't decided (Y7).** An unknown that an alternative reads and nothing fixes is refused by name. One that an alternative does *not* read, and another alternative does, can be any number there, and the point is decided.

## 5. G13.3: a choice after `free`

- Step G12's reader is the only one. The restriction that a choice in the body follows a shared choice is gone, and the graph is a disjunction inside the quantifiers (Y8). A `match` on an unknown is read the same way.
- **T5**: the mutant that quantifies the guard's read apart states `∃ y, (∃ y, y ≤ 1) ∧ v = y ∨ v = 7`. It admits 5, the graph excludes 5, and its proof is refused.
- **T6**: a chain of aliases of a failing binding is recognised through the variables, and `aliasF_empty` proves the graph empty. `sucAlias`, a successor of a failing binding inside a choice, isn't read, and keeps a refusal (Y10).

## 6. Which older pins moved, and why (Y9)

Step E10's tests need queries without a generated readable theorem, so that one can be registered by hand. `relW`, `relV`, `relU` and `relR` returned `w <|> x` after `free` bindings, which G13.3 reads. They now bind a guarded term locally (`let r := (atom!(z = w) &> w); …`), which stays refused. One message of `relW` changed with it. The four registrations and their refusals are tested as before. `dq` and `sq` of `E11DiamondBase` changed in the same way for the same reason.

| Module | Moved | Why |
| --- | --- | --- |
| `G12Undef` | `freeOnly`, `throughVar`: from refusals to graphs | G13.3, T6 |
| `A6Tests`, `A7Tests` | `atomR`, `skip`: a `match` on an unknown has its graph, and claims read through it; a retry adds 13 declarations, not 12 | G13.3 |
| `M4Tests` | `maxLo` has its graph | G13.3 |
| `U2Tests` | `withChoice`, the unsupported body, now binds the choice locally | G13.3 |
| `G10Choice`, `G11Closed` | one point each: from "ranges over all numbers" to decided | G13.2 |
| `G12Table` | the six rows of §2 | T1 |

## 7. Deviations and choices

- **D1 (T2).** A pair query whose field is `succ y` written in the pair is refused by the pairing, so those variants bind it first (`let z := succ y`). A pair below a choice is refused too, so "one unknown fixed by different fields under different alternatives" is tested on the bare proposition, with a command of the test module (`#solve`). A field that always fails is tested on the number route.
- **D2.** Files outside the brief's list: `Audit/Library.lean` and the entries of the new modules; `scripts/checks.d/100-E9-test-options.sh` and row CT2 of `doc/CHECKS.md`, for the two mutant options; the older tests of §6. `PairEnvEmit.lean` isn't touched.
- **C1.** A choice in the body is read with a public input alone too, with no private binding (`noneF`): refusing it would have needed a special case.
- **C2 (Y7).** An equation among the guards fixes an unknown, after the fields and the choices. The old command accepted one that stood directly below its quantifier, and refusing it now would have been a loss.
- **C3.** `#logic_graph_decide` uses the new procedure only when an unknown isn't bounded by a shared choice. Points that were decided before keep their proofs and messages.

## 8. Proposals

- **P1.** Seven of the twelve remaining kinds are closed pairs that the pairing doesn't read, and for three of those the reason is a numeral where an unknown is expected (no binding, and a deterministic one with and without a guard). A pairing rule for numerals is the place to start.
- **P2.** Goodness, typing and discovery evidence for a closed program without unknowns would complete the three closed number kinds.
