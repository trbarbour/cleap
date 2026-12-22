# Task brief: step A8 (an unknown that is never used; a recursion that steps by two)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I11-V22-A7-P21-G12-M6.md` (section 3), and `doc/DESIGN.md` Q26

**Near the root:** `Cleap/Bridge/Extract.lean` (`source%`) and the pairing emitters. If `Lift.lean` or `CaseTree.lean` must change, stop and report: `doc/TASK-P22.md` has them.

## Goal and scope

A program with an unknown that nothing reads is refused today by a side condition that prints a metavariable. And `half`, the first recursion that a user writes with three alternatives, lifts and has no source term.

Parts, in stop order:

- **A8.1** The unused unknown refused by name.
- **A8.2** The unused unknown paired.
- **A8.3** A source term for a recursion that steps by two.
- **A8.4** `half` paired.

You may edit the modules above, `Cleap/Source/` for a derived term and its theorem, and new `Cleap/Bridge/A8*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run in Lean 4.25.0 at `6b8d971`:

- `half`, by `zero`, `succ zero` and `succ (succ n)`, lifts today. `source%` refuses a query that calls it: "the recursion's `match` inspects the predecessor of its recursive parameter".
- **The review's proposal holds: no new eliminator is needed.** Compute the results at `n` and `n + 1` together, starting from those at 0 and 1; the step passes on the second and computes the next from the first; take the first at the end. `rec2_iff` in the appendix says that this derives exactly what the direct recursion derives, for every value of the argument, **partial numbers included**, for any result type and any step (`propext`, `Quot.sound`). It uses `recNat`, pairs and `let` as they are.
- The partial cases, by theorem: `half failed` and `half (succ failed)` have no result; `half (succ (succ failed))` has `succ ⊥`.

The reason that it works is that a pair is lazy in the source: the result at `n + 1` is not demanded to have the one at `n`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Z1 | The refusal | "`y` is never used", with the binder as the source spells it, before the side condition is tried. |
| Z2 | Then paired | In the source an unused binding is invisible already, whatever it binds (`Derives.let_unused_iff`), and needs no value. The readable graph does: there the unknown ranges over total values, and `∃ y, P` with `P` not reading `y` is `P` only when there is one. The rule asks for that value explicitly; a private type without one keeps the refusal. |
| Z3 | What it keeps | The unknown is still allocated: its root stays in the footprint, and the other roots don't move. The program isn't rewritten without it. |
| Z4 | Used by a guard only | Is used. The rule doesn't apply. |
| Z5 | An unused **public** input | Stays in the interface and in the graph. Never dropped. |
| Z6 | The term | `rec2` is a defined term over the existing constructors, with `rec2_iff` as its meaning. No new former in `Tm`, and so no change to its other functions. |
| Z7 | What `source%` reads as it | A recursion with the alternatives `zero`, `succ zero`, `succ (succ n)`, whose recursive calls are all at `n`. The outer predecessor in a branch is `succ n`. Anything else keeps its refusal, by name: a call at `succ n`, four alternatives, a change of another argument. |
| Z8 | The meaning is the direct one | The public statement speaks of the direct recursion (`Iter2`) as well as the term, so that a reader doesn't have to know the encoding. |
| Z9 | If pairing resists | The lifted function recurses by two levels of the number at one level of fuel. If no rule relates that to the pair without an extensionality principle or a new measure, stop with A8.3, and write down the statement that is missing. **Then** compare with an explicit eliminator (its own `Tm` former), listing every function over `Tm` that it would touch. Don't add it in this step. |

## Theorems

| Id | Statement |
| --- | --- |
| H1 | The graph of a query with an unused private unknown is that of its body, by Z2's witness; the source side is `let_unused_iff`. |
| H2 | `rec2_iff`, in `Cleap/Source/`. |
| H3 | `half` paired: soundness and coverage through the public assembler. |

## Tests

| Id | Test |
| --- | --- |
| T1 | An unknown not used at all; used by a guard only; used under one arm only; two unused; an unused one between two used ones, with the roots printed. |
| T2 | An unused public input: still in the interface. |
| T3 | `half` at 0 to 5; at `failed`, `succ failed`, `succ (succ failed)`; at a shared unknown read again after the call; with a hole at the argument and with one two levels down. |
| T4 | A mutant whose step computes from the second result and not the first; one with the starting pair exchanged. Each differs at a named number. |
| T5 | Each shape that Z7 refuses, with its message. |

## Acceptance criteria

1. Axioms: `propext`, `Quot.sound`. No `sorry`.
2. The source language has the constructors that it had.
3. Every program paired before: target and pins unchanged.

## Out of scope

A recursion that calls itself at both predecessors, which the same pair would serve. A course of values. Four alternatives.

## What to report back

`doc/reports/REPORT-A8.md`, and the entry `doc/trace/A8.md`: whether H3 was reached, and by which rule; the shapes that remain refused.

## Appendix: the recursion by two, as compiled

```lean
import Cleap.Source.Renaming
namespace Cleap.Source
variable {Γ : Ctx} {c : Ty}
/-- Recursion on a number whose step sees the result two below: `z` at 0, `o` at 1, `f` at `n + 2` with
`n` as `#1` and the result at `n` as `#0`. -/
inductive Iter2 (ρ : Env Γ) (z o : Tm Γ c) (f : Tm (c :: .nat :: Γ) c) : Val .nat → Val c → Prop
  | bot {n : Val .nat} : Iter2 ρ z o f n .bot
  | zero {v : Val c} : Derives ρ z v → Iter2 ρ z o f .nzero v
  | one {v : Val c} : Derives ρ o v → Iter2 ρ z o f (.succ .nzero) v
  | succ {u : Val .nat} {r v : Val c} :
      Iter2 ρ z o f u r → Derives (.cons r (.cons u ρ)) f v → Iter2 ρ z o f (.succ (.succ u)) v
/-- The step's variables where the pair of adjacent results is `#0` and the smaller number `#1`, below
one more binding of the result. -/
def twoRenT : Ren (.nat :: Γ) (c :: .pair c c :: .nat :: Γ)
  | _, .here => .there (.there .here)
  | _, .there x => .there (.there (.there x))
def twoRen : Ren (c :: .nat :: Γ) (c :: .pair c c :: .nat :: Γ)
  | _, .here => .here
  | _, .there x => twoRenT _ x
def pStep (f : Tm (c :: .nat :: Γ) c) : Tm (.pair c c :: .nat :: Γ) (.pair c c) :=
  .pair (.snd (.var .here)) (.let_ (.fst (.var .here)) (f.rename twoRen))
/-- **The recursion by adjacent results.** -/
def rec2 (s : Tm Γ .nat) (z o : Tm Γ c) (f : Tm (c :: .nat :: Γ) c) : Tm Γ c :=
  .fst (.recNat s (.pair z o) (pStep f))
theorem ren_ok {ρ : Env Γ} {u : Val .nat} {p : Val (.pair c c)} {r : Val c} :
    Env.Agree twoRen (Env.cons r (.cons u ρ)) (.cons r (.cons p (.cons u ρ))) := by
  intro a x
  cases x with
  | here => rfl
  | there x => cases x with
    | here => rfl
    | there _ => rfl
theorem pStep_iff {ρ : Env Γ} {u : Val .nat} {p : Val (.pair c c)} {f : Tm (c :: .nat :: Γ) c} {a b : Val c} :
    Derives (.cons p (.cons u ρ)) (pStep f) (.pair a b) ↔
      (a = .bot ∨ Le (.pair .bot a) p) ∧ ∃ r, (r = .bot ∨ Le (.pair r .bot) p) ∧ Derives (.cons r (.cons u ρ)) f b := by
  simp only [pStep, Derives.pair_pair_iff, Derives.snd_iff, Derives.var_iff, Derives.let_iff, Derives.fst_iff,
    Derives.rename_iff f ren_ok, Env.get]
theorem sound {ρ : Env Γ} {z o : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {n : Val .nat} {w : Val (.pair c c)}
    (h : Iter ρ (.pair z o) (pStep f) n w) : ∀ a b, Le (.pair a b) w → Iter2 ρ z o f n a ∧ Iter2 ρ z o f (.succ n) b := by
  induction h with
  | bot => intro a b h; cases h
  | zero h =>
    intro a b hl
    obtain ⟨h1, h2⟩ := Derives.pair_pair_iff.mp (h.mono hl)
    exact ⟨.zero h1, .one h2⟩
  | succ _ hd ih =>
    intro a b hl
    obtain ⟨h1, r, h2, h3⟩ := pStep_iff.mp (hd.mono hl)
    refine ⟨?_, .succ ?_ h3⟩
    · rcases h1 with rfl | h1
      · exact .bot
      · exact (ih _ _ h1).2
    · rcases h2 with rfl | h2
      · exact .bot
      · exact (ih _ _ h2).1
theorem up {ρ : Env Γ} {z o : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {m : Val .nat} {v : Val c}
    (h : Iter ρ (.pair z o) (pStep f) m (.pair .bot v)) :
    Iter ρ (.pair z o) (pStep f) (.succ m) (.pair v .bot) :=
  .succ h (pStep_iff.mpr ⟨.inr (.refl _), .bot, .inl rfl, .bot⟩)
theorem complete {ρ : Env Γ} {z o : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {n : Val .nat} {v : Val c}
    (h : Iter2 ρ z o f n v) : (v = .bot ∨ Iter ρ (.pair z o) (pStep f) n (.pair v .bot)) ∧
      ∀ m, n = .succ m → v = .bot ∨ Iter ρ (.pair z o) (pStep f) m (.pair .bot v) := by
  induction h with
  | bot => exact ⟨.inl rfl, fun _ _ => .inl rfl⟩
  | zero h => exact ⟨.inr (.zero (Derives.pair_pair_iff.mpr ⟨h, .bot⟩)), fun _ h => nomatch h⟩
  | one h =>
    have h1 := Iter.zero (z := .pair z o) (f := pStep f) (Derives.pair_pair_iff.mpr ⟨.bot, h⟩)
    exact ⟨.inr (up h1), fun m e => by cases e; exact .inr h1⟩
  | @succ u r v _ hd ih =>
    have h1 : Iter ρ (.pair z o) (pStep f) (.succ u) (.pair .bot v) := by
      rcases ih.1 with e | h
      · exact Iter.succ (r := .bot) .bot (pStep_iff.mpr ⟨.inl rfl, _, .inl e, hd⟩)
      · exact .succ h (pStep_iff.mpr ⟨.inl rfl, _, .inr (.refl _), hd⟩)
    exact ⟨.inr (up h1), fun m e => by cases e; exact .inr h1⟩
/-- **Both directions, partial numbers included.** -/
theorem rec2_iff {ρ : Env Γ} {s : Tm Γ .nat} {z o : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {v : Val c} :
    Derives ρ (rec2 s z o f) v ↔ ∃ n, Derives ρ s n ∧ Iter2 ρ z o f n v := by
  simp only [rec2, Derives.fst_iff, Derives.recNat_iff]
  constructor
  · rintro (rfl | ⟨n, hs, h⟩)
    · exact ⟨.bot, .bot, .bot⟩
    · exact ⟨n, hs, (sound h _ _ (.refl _)).1⟩
  · rintro ⟨n, hs, h⟩
    exact (complete h).1.imp id fun h => ⟨n, hs, h⟩
/-- `half`. -/
def half (s : Tm Γ .nat) : Tm Γ .nat := rec2 s .nzero .nzero (.succ (.var .here))
theorem half_failed {v : Val .nat} : Derives .nil (half .failed) v ↔ v = .bot := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := rec2_iff.mp h
    cases Derives.failed_iff.mp h1
    cases h2; rfl
  · rintro rfl; exact .bot
theorem half_succ_failed {v : Val .nat} : Derives .nil (half (.succ .failed)) v ↔ v = .bot := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := rec2_iff.mp h
    cases h2 with
    | bot => rfl
    | zero => cases h1
    | one => cases h1 with | succ h1 => cases Derives.failed_iff.mp h1
    | succ => cases h1 with | succ h1 => cases Derives.failed_iff.mp h1
  · rintro rfl; exact .bot
theorem half_succ_succ_failed : Derives .nil (half (.succ (.succ .failed))) (.succ .bot) :=
  rec2_iff.mpr ⟨.succ (.succ .bot), .succ (.succ .bot), .succ .bot (.succ .bot)⟩
end Cleap.Source
```
