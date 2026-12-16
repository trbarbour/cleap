# Report: step N4 (atom pairings from a lemma library)

16 December 2026 · plan: Fable's design review for slice N4 (there is no TASK brief; this report records the plan and its decisions) · design: `doc/DESIGN.md` D12, D32, D34, D37, L4, L15 · code: `Cleap/Bridge/PVal.lean`, `Cleap/Bridge/PairSound.lean`, `Cleap/Bridge/AtomPairedGen.lean` (new) · trace: `doc/TRACE.md` §38

This report covers **part N4a**, the soundness half. Part N4b (completeness, the general `paired_of`, the mutants that need it) follows in a separate PR and extends this report.

> **The soundness half of an atom pairing is assembled from one rule per source former, with no computation of the program's meaning.** Step C3d proved Astra's two branches by computing their joint meaning (`AtomPaired.twoP_semA`). Here eight programs, among them a shared operand, repeated operands, a `match`, two unknowns with an infinite answer set and a let-bound choice read three times, get `X_sound : answersA S X b → Obs (source% X) b` from the rules of `PairSound` alone.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Decisions (Fable's design)

| Question | Decision | Alternatives rejected |
| --- | --- | --- |
| The shape of the general result | A **library of per-former lemmas** (`Snd.var`, `Snd.let_`, `Snd.choice`, `Snd.guard`, `SndB.atom`, `Snd.case`, …), syntax-directed so a later generator is mechanical | A theorem over reflected target syntax: the target is a shallow embedding, so this is re-implementing the lifter in Lean, the verified lifter D34 rules out. A generator now: only once the lemma shapes are stable. |
| How target terms are read | **`pval σ t`, a approximate-value reading** of reference terms (`⊥` where `semA` fails or cuts), anchored to `semA` by `pval_iff` | `semA` alone: `let y := succ failed` has no `semA` value, but the source needs `succ ⊥` for a later `match`. **Decision to record (proposal):** `pval` is a second reading of the runtime, justified only through `pval_iff`. |
| Ground terms that are not numbers | `gval`: `app 0 []` zero, `app 1 [g]` a successor, anything else `⊥`, **approximately** (`app 1 [junk]` is `succ ⊥`) | Decoding the whole term or nothing: unsound for a `match` whose successor branch ignores the predecessor (the target picks the branch, the source would see `⊥`). |
| Sharing | No hypothesis: an environment entry is `pval σ t` for the one `σ`, so every inlined copy of `t` reads the same value (call-time choice) | |
| Repeated operands | The operand lists related pairwise (`OpsRel`); `linVal` and `opsVal` sum in the same order | |
| Generated matchers | One generic lemma `IsCaseL.toRef`: a matcher given by its defining equations (each `rfl`) is the reference `caseL` through `toRef` | Per-matcher proofs. |
| Fragment v1 | Closed, result `nat`: variables, `nzero`, `succ`, `failed`, `free`, `let_`, `choice`, `caseNat`, `guard` with `atom` over bound variables | Excluded: `=:=` (bind guards; `positive`, `u6q` stay hand-proved), let-bound `bit` atoms, pairs, `recNat`, `checked`. |

## 2. What was built (N4a)

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| The approximate number of a ground term; the approximate value of a term | `gval`, `pval`, `gval_iff` | p |
| **`pval` agrees with the joint semantics on values** | `pval_iff` | p |
| `pval` of `choice2`, of `ensure.L` over a hole-free condition | `pval_choice2`, `pval_ensureL` | none |
| The reference case function and what it reads | `caseG`, `caseL`, `choose_narrow`, `pval_caseL` | p |
| The soundness relation and one rule per former | `Snd`, `Snd.var`, `.free`, `.nzero`, `.succ`, `.failed`, `.let_`, `.choice`, `.guard`, `.atom`, `.case`, `SndB.atom` | p / pQ |
| Operand lists sum alike | `OpsRel`, `linVal_opsVal` | p |
| **Every joint answer of a `Snd`-related program is an observation** | `answersA_sound` | pQ |
| A generated matcher is `caseL` through `toRef` | `IsCaseG`, `IsCaseL`, `IsCaseL.toRef`; `toRef_choice2` | pQ |
| Soundness of `twoGuards`, `between`, `rep1`, `rep2`, `gt`, `evens`, `predAtom`, `letChoice` | `X_snd`, `X_sound` | pQ |
| A lifter that drops a repeated operand cannot be related | `dropped_operand` | none |

p = `[propext]`, pQ = `[propext, Quot.sound]`. The generated-code audit of the module's closure is pinned (243 declarations, 305 proofs).

## 3. Findings

- The plan's stop condition ("the fragment must exclude shared operands or repeated coefficients") did not fire: both are handled with no extra hypothesis.
- A generated matcher whose successor branch ignores the predecessor has the continuation type `Unit → N.L`, not `N.L → N.L` (`.succ _ =>`). `IsCaseG` covers the binding form; `letChoice` binds the predecessor.
- `exact` with an unknown `let`-bound target term leaves the unifier with `?f () =?= t` problems; the proofs name the bound target term (`t₁ := …`) where it is a choice or a case.

## 4. Proposals and items for Tim (DESIGN.md is not edited)

- **Decision (proposal):** `pval` as the bridge's approximate-value reading of the runtime, anchored by `pval_iff` (§1).
- Whether `SourceLevelA` results may register as the capability `source` (tied to N2; N4 registers nothing).
- `=:=` together with atoms is out of the fragment; the natural next slice.

## 5. Open (N4b)

- Completeness: framed valuations built from a derivation (`Cmp`, footprints, `RootsOK`), the general `paired_of`, `two_paired_gen` with the statement of `two_paired`, and `SourceLevelA.of_ref`.
- Mutants that need a concrete joint answer: `rep1` with a dropped coefficient, `letChoice` with the choice duplicated (run-time choice).
