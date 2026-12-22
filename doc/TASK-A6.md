# Task brief: step A6 (a case whose branch reads its scrutinee: pairing through a refined term)

21 December 2026 (second round) · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V20-M4-G10-A5-P19-E13-I7-I8-I9.md` (section 2, A5), and `doc/DESIGN.md` Q26, D43

**Near the root:** `Cleap/Meta/PairTarget.lean` (about 125 modules downstream), and a source module it imports. `doc/TASK-V21.md` also edits `PairTarget.lean`, in the validator's part; land one, then refresh the other.

## Goal and scope

A5 found that a program whose branch reads its own scrutinee can't be paired: the lifter reads the constructor there and `source%` the variable. It proved that refining one case preserves meaning. This step serves such programs, with the original source term as the specification.

Parts, in stop order:

- **A6.1** The refinement of a whole term, and its theorem.
- **A6.2** Pairing predicts from the refined term; every claim is about the original.
- **A6.3** The trace names the right subterm.
- **A6.4** The orphaned search helpers retired.
- **A6.5** The leading-atom summary shared within one listing.

You may edit `Cleap/Source/CaseRefine.lean`, the prediction and trace parts of `Cleap/Meta/PairTarget.lean`, what assembles claims from a pairing, `Cleap/Bridge/AbsSearch.lean`, `AbsCases.lean`, and new `Cleap/Bridge/A6*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run in Lean 4.25.0 against the project's own modules on `main` at `2be31e9`:

- **The theorem holds for whole terms.** `refineAll`, by recursion on the original term, and `refineAll_iff : ∀ ρ v, Derives ρ e v ↔ Derives ρ (refineAll e) v`, every construct included (recursion through `Iter`). The code is in the appendix.
- After it, `findLimit` finds nothing in three nested examples (a case on the same variable inside a branch; a case on the predecessor; a case inside a recursion's step).
- **The prediction already matches.** `emitTarget` given `refineAll (source% q)` in place of `source% q` succeeds for `privR`, `privS`, a branch that reads the scrutinee in an atom and returns it, a second case on another private number, and a case inside a `let`; and still for `pubR`. The existing rule for a `let` substitutes the bound constructor and allocates no root, so no new rule was needed. With the plain term each of the five is refused, as now.
- **Two shapes stay refused.** A case on the predecessor of the same number: refused by the table of matchers, and equally for a control that never reads its scrutinee, so refinement isn't the cause. A second case on the *same* variable inside its successor branch: the prediction and the program differ (`hole` against an unreduced `.toRef`). That one is open.

Not run: anything after the target (soundness, coverage, the graph) for a refined program.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Z1 | Two terms | `source% q` stays as it is and is what every public claim, diagnostic and graph is about. The refined term is derived from it by a function, with its theorem. `source%` never emits the refined term. |
| Z2 | Where the two meet | One place: the assembler rewrites a claim about `refineAll e` to one about `e` by `refineAll_iff`. A claim that can't be carried back this way (one that speaks of the term's shape and not of what it derives) is found and listed, not assumed. |
| Z3 | When it refines | Only a case on a variable that a branch reads, so that every other program keeps its present target and pins. |
| Z4 | Terminates | By recursion on the original. A binding the pass introduces is never itself refined again. |
| Z5 | Positions | A path in the refined term maps back to a path in the original, through weakening. A message shows the original's subterm. An introduced binding has no origin of its own and says "introduced by refining the case at …". |
| Z6 | The remaining limit | `PairingLimit` stays for a shape that still fails after refinement, with a new constructor for it. The second case on the same variable: find the cause; serve it if it is a missing reduction of a known constructor, and otherwise name it. |
| Z7 | Trace lookup | By structural path and binder occurrence. The source location is for presentation. When no unique entry matches, the enclosing one is returned and marked approximate. |
| Z8 | Orphans | `admCertS` and `rootCertS?` go, after a search for users; their behavioural examples become tests of the extended library. |
| Z9 | Sharing within a listing | The summary depends on the chain, the binders' interpretation and the environment entries it read. A lemma that it agrees when those agree, then one summary for all root requests of a listing. It isn't carried beneath a binder. The checker's replay doesn't use it. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | `refineAll_iff`, for every term and environment. |
| H2 | Soundness and coverage of `privR` and `privS`, about `source%`'s term, by the public assembler. |
| H3 | The graph of `privR` at input `n`: exactly `0` and `n`. (A5's H2, now of the lifted program.) |
| H4 | Z9's agreement lemma. |

## Tests

| Id | Test |
| --- | --- |
| T1 | The five programs above, through every public command. At a positive input `n`, `privR` admits `0` and `n`; at `0`, one value. |
| T2 | A mutant lifter output (the scrutinee read as the variable's hole in the branch): refused. The independence of the two readers is what this tests. |
| T3 | A partial successor in the scrutinee; shadowing (`shadowR`); nested cases. |
| T4 | Z7: two subterms with one span; the message names the right one. |
| T5 | Every program paired before: target, types and pins unchanged. |
| T6 | Z9: an irrelevant entry changed (same summary), then the entry of the first false atom (recomputed). |

## Acceptance criteria

1. No claim about the refined term is public.
2. Axioms: `propext`, `Quot.sound`. No `sorry`; `partial def` in metaprogram code only.

## Out of scope

A case on the predecessor of the same number (the table of matchers). A match on a pair.

## What to report back

`doc/reports/REPORT-A6.md`, and the entry `doc/trace/A6.md`: what Z2 couldn't carry back; the cause of the remaining shape; the rebuild set.

## Appendix: the prototype

Compiled in this round on Lean 4.25.0 against `Cleap.Source.CaseRefine`; `refineAll_iff` depends on `propext` and `Quot.sound`. Use it or replace it.

```lean
/-- Whole-term refinement, by recursion on the ORIGINAL term. -/
def refineAll : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .var x => .var x
  | _, _, .let_ e b => .let_ (refineAll e) (refineAll b)
  | _, _, .choice a b => .choice (refineAll a) (refineAll b)
  | _, _, .failed => .failed
  | _, _, .zero => .zero
  | _, _, .one => .one
  | _, _, .pair a b => .pair (refineAll a) (refineAll b)
  | _, _, .fst e => .fst (refineAll e)
  | _, _, .snd e => .snd (refineAll e)
  | _, _, .caseBit s t f => .caseBit (refineAll s) (refineAll t) (refineAll f)
  | _, _, .nzero => .nzero
  | _, _, .succ e => .succ (refineAll e)
  | _, _, .caseNat s z f =>
    match s with
    | .var x => if z.readsIdx x.idx || f.readsIdx (x.idx + 1) then refineCase x (refineAll z) (refineAll f)
                else .caseNat (.var x) (refineAll z) (refineAll f)
    | s => .caseNat (refineAll s) (refineAll z) (refineAll f)
  | _, _, .free => .free
  | _, _, .eq a b => .eq (refineAll a) (refineAll b)
  | _, _, .guard c e => .guard (refineAll c) (refineAll e)
  | _, _, .atom r ts k => .atom r ts k
  | _, _, .recNat s z f => .recNat (refineAll s) (refineAll z) (refineAll f)
  | _, _, .checked o x y => .checked o x y

def Same {Γ : Ctx} {a : Ty} (e e' : Tm Γ a) : Prop := ∀ (ρ : Env Γ) (v : Val a), Derives ρ e v ↔ Derives ρ e' v

theorem iter_same {Γ : Ctx} {c : Ty} {z z' : Tm Γ c} {f f' : Tm (c :: .nat :: Γ) c} (hz : Same z z') (hf : Same f f') {ρ : Env Γ} {n v} (h : Iter ρ z f n v) : Iter ρ z' f' n v := by
  induction h with
  | bot => exact .bot
  | zero h => exact .zero ((hz _ _).mp h)
  | succ _ h ih => exact .succ ih ((hf _ _).mp h)
theorem Same.symm {Γ : Ctx} {a : Ty} {e e' : Tm Γ a} (h : Same e e') : Same e' e := fun ρ v => (h ρ v).symm
theorem caseNat_same {Γ : Ctx} {c : Ty} {s s' : Tm Γ .nat} {z z' : Tm Γ c} {f f' : Tm (.nat :: Γ) c} (hs : Same s s') (hz : Same z z') (hf : Same f f') : Same (.caseNat s z f) (.caseNat s' z' f') := by
  intro ρ v; simp only [Derives.caseNat_iff, hs _ _, hz _ _, hf _ _]

theorem refineAll_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Same e (refineAll e) := by
  induction e with
  | var | failed | zero | one | nzero | free | atom | checked => intro ρ v; exact Iff.rfl
  | let_ _ _ h₁ h₂ => intro ρ v; simp only [refineAll, Derives.let_iff, h₁ _ _, h₂ _ _]
  | choice _ _ h₁ h₂ => intro ρ v; simp only [refineAll, Derives.choice_iff, h₁ _ _, h₂ _ _]
  | pair _ _ h₁ h₂ => intro ρ v; simp only [refineAll, Derives.pair_iff, h₁ _ _, h₂ _ _]
  | fst _ h => intro ρ v; simp only [refineAll, Derives.fst_iff, h _ _]
  | snd _ h => intro ρ v; simp only [refineAll, Derives.snd_iff, h _ _]
  | caseBit _ _ _ h₁ h₂ h₃ => intro ρ v; simp only [refineAll, Derives.caseBit_iff, h₁ _ _, h₂ _ _, h₃ _ _]
  | succ _ h => intro ρ v; simp only [refineAll, Derives.succ_iff, h _ _]
  | eq _ _ h₁ h₂ => intro ρ v; simp only [refineAll, Derives.eq_iff, h₁ _ _, h₂ _ _]
  | guard _ _ h₁ h₂ => intro ρ v; simp only [refineAll, Derives.guard_iff, h₁ _ _, h₂ _ _]
  | recNat _ _ _ h₁ h₂ h₃ =>
    intro ρ v; simp only [refineAll, Derives.recNat_iff, h₁ _ _]
    exact ⟨fun ⟨n, a, b⟩ => ⟨n, a, iter_same h₂ h₃ b⟩, fun ⟨n, a, b⟩ => ⟨n, a, iter_same h₂.symm h₃.symm b⟩⟩
  | caseNat s z f h₁ h₂ h₃ =>
    unfold refineAll
    split
    · split
      · intro ρ v; exact (caseNat_same (fun _ _ => Iff.rfl) h₂ h₃ ρ v).trans (refineCase_iff _ _ _)
      · exact caseNat_same (fun _ _ => Iff.rfl) h₂ h₃
    · exact caseNat_same h₁ h₂ h₃
```
