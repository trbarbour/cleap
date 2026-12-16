# Report: step N4 (atom pairings from a lemma library)

16 December 2026 · plan: Fable's design review for slice N4 (there is no TASK brief; this report records the plan and its decisions) · design: `doc/DESIGN.md` D12, D32, D34, D37, L4, L15 · code: `Cleap/Bridge/PVal.lean`, `Cleap/Bridge/PairSound.lean`, `Cleap/Bridge/PairComplete.lean`, `Cleap/Bridge/AtomPairedGen.lean` (new) · trace: `doc/TRACE.md` §38

Part N4a (PR 77) is the soundness half; part N4b (§6) the completeness half, the general `paired_of`, and the mutants.

> **An atom pairing is assembled from one rule per source former, in both directions, with no computation of the program's meaning.** Step C3d proved Astra's two branches by computing their joint meaning (`AtomPaired.twoP_semA`). Here eight programs, among them a shared operand, repeated operands, a `match`, two unknowns with an infinite answer set and a let-bound choice read three times, get the full pairing `X_paired : SourceLevelA X.ctx (source% X) encNat X` from the rules of `PairSound` (soundness) and `PairComplete` (completeness) and the generic `paired_of`. `two_paired'` reproves C3d's `two_paired` statement this way, and `two_paired_L'` its generated-type form through `SourceLevelA.of_ref`. Two mutants (a dropped repeated operand, a duplicated let-bound choice) are refuted.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Decisions (Fable's design)

| Question | Decision | Alternatives rejected |
| --- | --- | --- |
| The shape of the general result | A **library of per-former lemmas** (`Snd.var`, `Snd.let_`, `Snd.choice`, `Snd.guard`, `SndB.atom`, `Snd.case`, …), syntax-directed so a later generator is mechanical | A theorem over reflected target syntax: the target is a shallow embedding, so this is re-implementing the lifter in Lean, the verified lifter D34 rules out. A generator now: only once the lemma shapes are stable. |
| How target terms are read | **`pval σ t`, an approximate-value reading** of reference terms (`⊥` where `semA` fails or cuts), anchored to `semA` by `pval_iff` | `semA` alone: `let y := succ failed` has no `semA` value, but the source needs `succ ⊥` for a later `match`. **Decision to record (proposal):** `pval` is a second reading of the runtime, justified only through `pval_iff`. |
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

## 5. Open after N4a

Done in N4b (§6).

## 6. Part N4b: completeness and the pairings

### 6.1 Decisions

| Question | Decision | Alternatives rejected |
| --- | --- | --- |
| How a source derivation yields a valuation | Root assignments `r : Path → GTerm`, read as `val r` (coherent by construction); `free` at root `p` sets `p` to the numeral above the derived value (`⊥` read as zero), `choice` at root `c` sets `c` to the side taken **before** the side runs | Building `σ` directly (coherence would need proving per step). |
| What a step may change | **Protected roots** `R`: `Cmp S R τ e t` promises an `r'` that agrees with `r` on `R`; `let` and `case` extend `R` by a prefix `X` covering the bound or scrutinised term (`Supp (X ++ R) t`), `choice` by its own root. A `free` or `choice` root must be outside `R`. | Fable's footprints (`AgreeOff F`, disjointness of `F` with the supports): equivalent here, but protected sets need no disjointness premises and no set algebra; every side condition is a `decide` on a concrete list. |
| Supports | `Supp R t`, inductive over numerals, holes, choices, `fail`, `cut` (no guards: let-bound guarded terms are outside fragment v1); closed under the case function (`Supp.caseL`) and inherited by the predecessor a case selects (`Supp.csel`) | |
| Sorts | `RootsOK S r`: every data root of `S` is a number and gets a numeral; `sorted_val` generalises `AtomPaired.sortOf_two`; branch sites are unconstrained (`Sorted` gives them no sort) | |
| Fuel | Completeness at fuel 1 (`case` needs one narrowing level); `paired_of` takes soundness at every fuel and completeness at one | |
| Top theorem | `paired_of (hs : ∀ n σ, Coherent σ → Snd σ .nil e (P n root)) (hc : Cmp S [] .nil e (P n root)) (hS : NatOnly S) : SourceLevelA S e encNat P` | |

### 6.2 What was built

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| The branch a case takes (`csel`), and the case reads it at fuel ≥ 1 | `csel`, `csel_of_pval_zero/succ`, `caseL_sel_zero/succ` | none / p |
| Supports and agreement | `Supp`, `pval_agree`, `csel_agree`, `Supp.csel`, `Supp.caseL`, `SuppEnv`, `envOf_agree` | none / p |
| Target environments | `TEnv`, `TEnv.get`, `envOf`, `envOf_get` | none |
| Sorted root assignments | `RootsOK`, `NatOnly`, `sorted_val`, `upd`, `RootsOK.upd_data/upd_branch` | p |
| The completeness relation and one rule per former | `Cmp`, `Cmp.var`, `.nzero`, `.failed`, `.succ`, `.free`, `.let_`, `.choice`, `.atom`, `.case` | none to pQ (`Cmp.case`: none; `Cmp.atom`: pQ) |
| **Every observation of a `Cmp`-related program is a joint answer** | `answersA_complete` | pQ |
| **The general pairing** | `paired_of` | pQ |
| Completeness of the eight examples | `X_cmp` (fuel-generic; `predAtom`, `letChoice` at `n + 1`) | pQ |
| **The eight pairings** | `X_paired`; `two_paired'` (C3d's statement); `SourceLevelA.of_ref`, `two_paired_L'`, `letChoice_paired_L` | pQ |
| Mutant: `rep1` with the repeated operand dropped (`atom!(x ≤ 2)`) answers 2, which `x + x ≤ 2` excludes | `rep1M`, `rep1_not_two`, `rep1M_answers_two`, `rep1M_unpaired` | pQ |
| Mutant: `letChoice` with the bound choice duplicated (run-time choice) answers 1, which the source excludes | `letChoiceM`, `letChoice_not_one`, `letChoiceM_answers_one`, `letChoiceM_unpaired` | pQ |

The generated-code audit pin of `AtomPairedGen`'s closure moves to 251 declarations and 321 proofs (the two mutants).

### 6.3 Findings

- No stop condition fired. `NatOnly` is one four-line tactic for every generated context (`natOnly_tac X.ctx X.ctxR`); each example's completeness proof is one term of rule applications, the same shape as its soundness proof.
- Sharing is checked, not assumed: a lifter that gave two `free`s (or a `free` and a `choice`) the same root would need a root already protected, so the rule's side condition fails.
- The mutants are refuted by `Derives` inversion on the source plus one concrete joint answer (`decide +kernel`); the generic pairing of the unmutated program is not needed for the refutation.

### 6.4 Open

- A generator emitting `X_snd`/`X_cmp` from the lifter's output (deferred until the rule shapes are stable, as planned).
- Fragment v2: `=:=` bind guards next to atoms (N6), let-bound `bit` atoms, `recNat`, `checked`.
