# Report: step N3 (structural recursion and the checked conditional in the source)

16 December 2026 · plan: Fable's design review after step C3d, slice N3, on items 1–3 of `doc/reports/REPORT-S3.md` §5 (there is no TASK brief; this report records the plan and its decisions) · design: `doc/DESIGN.md` D32, D34, D35 · code: `Cleap/Source/Syntax.lean`, `Semantics.lean`, `Renaming.lean` (extended), `Cleap/Source/Recursion.lean`, `Cleap/Source/Checked.lean` (new), `Cleap/Bridge/RecPaired.lean`, `Cleap/Bridge/CheckedPaired.lean` (new), `KicsLean/MonoGeneric.lean` (three lemmas) · trace: `doc/TRACE.md` §37

> **`sumTo k` pairs with a recursive source term for every `k`, with no fuel on either side.** The source gains one recursion former, the recursor `recNat`, whose rules recurse on the *value* of the recursion argument, so a derivation is finite and `Obs` needs no fuel. `sumTo_obs` gives the exact observations of `sumToT k`; with step R1's `answers_iff` this is `sumTo_paired`. The only fuel bound is in the completeness direction stated against runs (`sumTo_complete`, `m₀ v = v + 1`).
>
> **The checked conditional has a source rule, and the argument order of D35 is operational.** `checked monus a b` reads both variables at once. The step S3 query `aFreeBFails` and a copy whose callee takes its arguments in the other order pair with the *same* source term, yet only the second is exhaustive (`d35_order_operational`).

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned. The existing S1/S3 statements, the `Tm`/`Derives` type signatures and `source%` are unchanged; all earlier pins hold.

## 1. Decisions (Fable's design)

| Question | Decision | Alternative rejected |
| --- | --- | --- |
| How function clauses enter the source | A recursor former `Tm.recNat s z f : Tm Γ c`, `f : Tm (c :: nat :: Γ) c` (`#0` the recursive result, `#1` the predecessor). No signature of top-level definitions. | A fixed signature with a call rule unfolding one clause (REPORT-S3 §5.1): needs mutual definitions in `Tm`, a `Derives` call rule and induction on derivations for R1–R3; more than this slice needs. |
| How the recursion step finds the predecessor | `recSucc`: `s ⇒ succ u`, `recNat u.quote z f ⇒ r`, `f` under `r, u` derives `v`. The predecessor's *value* is quoted back (`Val.quote`, `⊥ ↦ failed`), so the rule stays syntax-directed and finite. | Recursing on the syntax of `s`: `s` is an arbitrary term, not a numeral. |
| `source%` | Unchanged. Recursive source terms are written by hand; their theorems register as `paired`, not `source`. | Extending the reader to calls: a later slice (X1 for recursive definitions). |
| The checked conditional | `Tm.checked (o : Op2) (x y : Var Γ nat)`; rule: both variables total numbers `m`, `n`, `o.eval m n = some k`, `v ⊑ ofNat k`. One operation, `Op2.monus` (`b ≤ a`, `a − b`). The rule is order-free. | Encoding the callee's argument order in the rule: it changes flags only, never observations (§3). |
| Substitution | `subst` of `checked` is `failed`, as for `atom` (variables only; the N2 controls never meet it). `recNat` substitutes structurally under two binders. | |

**Limitation (proposed new D-entry, see §4):** the recursive result is bound once and the parameters other than the recursion argument are fixed; non-structural recursion, several recursive calls, and recursion over other types are not in this slice.

## 2. What was built

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| The recursor and its two rules; `Val.quote` | `Tm.recNat`, `Derives.recZero`, `Derives.recSucc` | none |
| Monotonicity in the value and in the environment (new `Env.Le`) | `Derives.mono` cases, `Derives.env_mono`, `Val.num?_le`, `linVal_le` | p |
| Quoted numerals derive exactly their approximations | `Derives.quote_iff` | p |
| The recursor as iteration on the value | `Iter`, `Iter.le`, `recNat_step`, `recNat_quote_iff`, `recNat_iff` | p |
| Renaming (R1) extended | `Derives.rename_iff` (recNat and checked cases) | pQ |
| Addition by recursion, exact on total values | `Tm.add`, `Recursion.add_total`, `add_derives` | p |
| **`sumTo` in the source, exact, no fuel** | `Recursion.sumTo_obs` | p |
| **`sumTo` paired, for every `k`** | `RecPaired.sumTo_paired` | pQ |
| The two directions against runs; the fuel bound only in completeness | `sumTo_sound`, `sumTo_complete` | pQ |
| The milestone query, registered `paired` | `sumTwo_paired` (`@[logic_capability Milestone.sumTwo paired]`) | pQ |
| **Mutant M5**: the step drops the successor; observes `1` at `k = 0`, which `sumTo 0` doesn't answer | `Recursion.sumToM_obs_one`, `RecPaired.m5` | pQ |
| The checked conditional and its rule | `Op2`, `Op2.eval`, `Tm.checked`, `Derives.checked`, `Derives.checked_iff` | none |
| `a` free, `b` failed: no observation | `Checked.afbf_obs` | none |
| `2 − 1` observes exactly `1` | `Checked.twoMinusOne_obs` | p |
| Generated rigid calls read through `toRef` | `NonDetHom.n_narrow`, `n_knownG`, `n_known` (`KicsLean/MonoGeneric.lean`) | |
| Both orders pair with the same source term, both empty | `CheckedPaired.afbf_paired`, `afbF_paired` | pQ |
| **D35's order is operational**: same pairing, different exhaustive flags | `d35_order_operational`; `#guard`s at fuel 0, 1, 2, 6 | pQ |
| `2 − 1` paired | `twoMinusOne_paired` | p |

p = `[propext]`, pQ = `[propext, Quot.sound]`. Pins in `Cleap/Source/Axioms.lean`, `RecPaired.lean`, `CheckedPaired.lean`.

## 3. Findings

- **A wildcard match on an indexed family pulls `propext` into every inversion lemma.** The prototype's `Val.quote : Val nat → Tm Γ nat` with a `_` case depended on `propext`; since `Derives.recSucc` mentions `Val.quote`, *every* `Derives` inversion lemma (and `e4_obs`, `atom_iff`, pinned axiom-free) acquired `propext`. Defining `Val.quote` over every type index (like `Val.num?`) keeps it, `Derives` and all earlier pins axiom-free. A pin caught this at once.
- **The callee's order is operational, the source rule order-free (D35).** `aFreeBFails` (callee `subP a b`) narrows the free `a` before meeting the failed `b` and is never exhaustive; `afbF` (callee `subQ b a`) fails at once and is exhaustive. Both have no answer and pair with `afbfT`. Recommend D35's text say: the callee's argument order is the operational rule, the source rule reads the arguments together, and the difference is in the flags only.

## 4. Proposals (DESIGN.md is not edited)

- **New D-entry (source recursion):** source recursion is the structural recursor `recNat` on numbers, recursing on the quoted value; one recursive result, fixed parameters. Alternatives rejected: a clause signature with a call rule (more machinery than needed for the current queries); recursion on syntax. Requirements: L8, L15; decision D34.
- **D35 addendum:** as in §3, second bullet.

## 5. Open

- `source%` does not read recursive definitions or checked conditionals; `sumTo` and the checked queries are paired by hand-written terms (`paired`, not `source`).
- Recursion over lists and other types, several recursive calls, and changing parameters.
- `Op2` has one operation; a second waits for a use.
