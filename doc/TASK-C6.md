# Task brief: step C6 (from the choices that a source demands to the count)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-C5.md`, [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) (section 2), `doc/reports/REPORT-CA4B.md` (sections 2 and 3) and `doc/DESIGN.md` D24, D33, D42, Q22

**Near the root:** C6.1 touches `Cleap/Std/`; lands alone. The rest is new files.

## Goal and scope

A count is the number of the target's derivations, each once (step C5). What a user wants to hear is that it is the number of ways in which the program can choose. For a small language this step proves it.

Parts, in stop order, each worth landing alone:

- **C6.1** `OpenSteps` in the contract of the owners of lifted types.
- **C6.2** Traces of a closed finite source language, as data, with their observation.
- **C6.3** The correspondence: for each value, the traces of a source term and the derivations of its translation, one to one.
- **C6.4** The bridge to `count`, by step C5, and the mutants.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on 4.36.0; the prototype is in the appendix.

- **C6.1:** `OpenSteps` for the owner's product, with its own probe, is proved in thirty lines with `propext` alone. Today a client writes the instance.
- **C6.2:** an evaluator with a heap, which reads its alternatives from a list and writes down each choice that it runs. The traces of the five programs of Q22 number 1, 2, 1, 2 and 4. One place that runs twice gives four traces, and a shared one two. `(coin, coin).1` has two, since the second choice isn't demanded.
- **C6.4, the mutants that make up for each other.** One pair of two independent choices has 4 traces, one pair that shares a choice has 2, and together they have 8. Join the first two and separate the second, and the parts have 2 and 4, and together 8 again, with equal results. **The lists of alternatives agree as well, all eight of them.** The places of the events differ: 1, 2, 3 against 1, 3, 3. Our own search counts 8 for both.

So a theorem about whole programs that speaks of results, of numbers, or of alternatives alone doesn't see this error. **Not run:** any proof of C6.3.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | The owner's law | A row of its own for counting, apart from `LawfulProbe`. For a generated type by transport, for the `Normalize` instance that clients use and no other. The product and the numbers first. A type without the row is refused for counts, by a message that names the row, and for nothing else |
| K2 | The language | Constants of a finite type, choice between two alternatives, `if`, pairs, projections, `let` that shares and isn't strict, and a named piece of code that runs at each use. The last is there so that one place can run twice. No recursion, unknowns or constraints. Typed by construction |
| K3 | An event | The place of the choice in the source and the alternative. Its identity is its position in the list: a second run is another position. So a trace has no names in it, and renaming needs no quotient |
| K4 | A valid trace | A list of alternatives that the evaluator uses up exactly, with the value and the events that come out. The evaluator is a function, so a trace determines both, and no proof is counted |
| K5 | The order | That of a demand of the whole value from left to right, as the search asks for it. Another order gives other lists and the same number of them. The report says that this isn't proved, or proves it |
| K6 | The translation | Into the runtime's own types (`KicsLean`), with supplies split as the generator splits them. It is written for this step. That the generator does the same is compared on examples, by definitional equality, and isn't claimed beyond |
| K7 | The statement | For each term **in any environment**: a relation between cells of the heap and identities of the target that is one to one. Under it, the evaluator and the search go step by step: the next event is the next open identity, with the same alternative. The whole program is the case of the empty environment. A statement for whole programs alone isn't enough |
| K8 | The result | Two functions, from valid traces for `v` to derivations of `v` and back, inverse to one another, with the places kept |
| K9 | Forgetting | A separate theorem: the values that have a trace are the values of the present source semantics of the same term, if it has one, or of the evaluator without its log |
| K10 | The proof's shape | The choice between a simulation in lockstep and the way of CA4B (fix the decisions, compare what each side reads, regions of identities) is open. The second needs no order of demands and proved recursion too. Try it first, on `let` and pairs, and record why if it isn't kept |

## Added on 24 December, after two reviews

From [the review of the Lean work](REVIEW-LEAN-THROUGH-413.md) (C6) and [the review of the Agda conclusion](REVIEW-CA5-CA6.md) (section 4). C6.1 and C6.2 were written before this; what it asks of them is a test each, and may come with C6.3.

| # | Question | Decision |
| --- | --- | --- |
| K11 | What is related, beside the values | A **partial** map of decisions, to the events so far. Agreement of the results under every total assignment is too weak. Where a choice is demanded for the first time, both sides grow by the same alternative, at a cell and an identity that are new. Where a shared cell is read again, neither grows. Where named code runs again, the identity is new and the place is the same. The relation between live cells and identities stays one to one when the environment grows |
| K12 | At the end | The trace is used up exactly, and the map has no choice that wasn't demanded. Else a choice in a field that nobody reads multiplies the count |
| K13 | Fixed decisions, and the order | K10 has fixed decisions tried first. They show which choices both sides read, whatever the order. They don't show K7's **next** event, and K3 makes the place in the list the identity: two independent choices that are read in opposite orders agree on every lookup, and their first places differ. So for the observer of K5 a second lemma says that a replay consumes the recorded alternatives in order. If that needs a simulation by steps, it stands beside the first lemma, or the proof changes over to it there. A result up to a permutation only is stated as such and isn't called K7 |
| K14 | The law and its instance | K1 already ties `OpenSteps` to the `Normalize` instance that clients get. A law for another normalizer is well typed. So a client with a competing instance of its own either gets the owner's pair of the two or is refused; it can still search |
| K15 | Budgets | A correspondence of derivations doesn't promise the same fuel on both sides. At fuel 0 our search finds the pair of a failure and a slow choice exhausted, and the same pair exchanged cut; at fuel 1 both are exhausted, and neither has an answer (run on 4.36.0). So statements about `count` keep their premise that the capsule is decided |

| Id | Further test |
| --- | --- |
| T7 | A pair of two choices of which only the first projection is read; two choices read in both orders, where the places tell the orders apart |
| T8 | The two pairs of K15, at fuel 0 and at fuel 1, as a test that stays. It is run again before any change of the order of search |
| T9 | A client in another file with a normalizer of its own and only the owner's law (K14) |
| T10 | A fault planted in the translation that a replay by the same translation accepts, and the relation of K11 refuses. The first place that doesn't match is named |

The order stays: this correspondence comes before any wider source language, and agreement with the generator on examples stays a question of its own.

## Tests

| Id | Test |
| --- | --- |
| T1 | The five programs: count, by the theorem and not by running both sides |
| T2 | The two mutants above, each alone and both together. For both together: equal counts, results and alternatives, and the correspondence of the parts refused |
| T3 | A shared choice that is read twice and runs once; code that is used twice and runs twice |
| T4 | A shared choice that isn't demanded; one that is demanded in one branch only |
| T5 | A type with the forgetful probe of step C5: no row, and refused for counts |
| T6 | Two owners of one law, or an instance for another `Normalize`: refused by the check of the contract |

## Acceptance criteria

1. Axioms at most `propext` and `Quot.sound`; the evaluator and the two functions of K8 use none, or the report says which.
2. No change to `Search.lean`, `Capsule.lean` or any answer.
3. If the correspondence is false for the translation of K6, the counterexample is the result of the step and comes back at once.

## Out of scope

The generator itself; recursion; unknowns and constraints; a change of what `count` promises to users. Q22 stays open for Lean's surface language.

## What to report back

`doc/reports/REPORT-C6.md`, `doc/trace/C6.md`: which shape of proof, what the statement needed that K7 doesn't say, and what recursion would add.

## Appendix: the prototype, as run

```lean
import KicsLean.CapsuleCount
/-! Prototype for C6: a source trace as data, its enumeration, the compensating mutants. -/
namespace C6
/-- closed finite fragment; `letS` shares its binding, `letN` names code that runs at each use -/
inductive Tm where
  | lit (b : Bool) | choice (site : Nat) (a b : Tm) | ite (c a b : Tm)
  | pair (a b : Tm) | fst (a : Tm) | snd (a : Tm) | var (i : Nat) | letS (a b : Tm) | letN (a b : Tm)
  deriving Repr, Inhabited
/-- what a name stands for -/
inductive Ent where | cell (p : Nat) | code (t : Tm) (ρ : List Ent)
  deriving Inhabited
inductive Whnf where | lit (b : Bool) | pair (p q : Nat)
  deriving Inhabited
inductive Cell where | todo (t : Tm) (ρ : List Ent) | done (w : Whnf)
  deriving Inhabited
structure Ev where (site : Nat) (alt : Bool) deriving DecidableEq, Repr
structure St where (heap : Array Cell := #[]) (input : List Bool) (log : List Ev := [])
inductive Res (α : Type) where | ok (a : α) (s : St) | need (site : Nat) | stuck
def Res.bind {α β} : Res α → (α → St → Res β) → Res β | .ok a s, f => f a s | .need i, _ => .need i | .stuck, _ => .stuck
def alloc (c : Cell) (s : St) : Nat × St := (s.heap.size, {s with heap := s.heap.push c})
mutual
def eval : Nat → Tm → List Ent → St → Res Whnf
  | 0, _, _, _ => .stuck
  | f+1, t, ρ, s => match t with
    | .lit b => .ok (.lit b) s
    | .choice i a b => match s.input with
      | [] => .need i
      | k :: ks => eval f (if k then b else a) ρ {s with input := ks, log := ⟨i, k⟩ :: s.log}
    | .ite c a b => (eval f c ρ s).bind fun w s => match w with
      | .lit true => eval f a ρ s | .lit false => eval f b ρ s | _ => .stuck
    | .pair a b => let (p, s) := alloc (.todo a ρ) s; let (q, s) := alloc (.todo b ρ) s; .ok (.pair p q) s
    | .fst a => (eval f a ρ s).bind fun w s => match w with | .pair p _ => force f p s | _ => .stuck
    | .snd a => (eval f a ρ s).bind fun w s => match w with | .pair _ q => force f q s | _ => .stuck
    | .var i => match ρ[i]? with
      | some (.cell p) => force f p s | some (.code t ρ') => eval f t ρ' s | none => .stuck
    | .letS a b => let (p, s) := alloc (.todo a ρ) s; eval f b (.cell p :: ρ) s
    | .letN a b => eval f b (.code a ρ :: ρ) s
def force : Nat → Nat → St → Res Whnf
  | 0, _, _ => .stuck
  | f+1, p, s => match s.heap[p]? with
    | some (.done w) => .ok w s
    | some (.todo t ρ) => (eval f t ρ s).bind fun w s => .ok w {s with heap := s.heap.setIfInBounds p (.done w)}
    | none => .stuck
end
inductive Obs where | lit (b : Bool) | pair (a b : Obs) deriving DecidableEq, Repr
/-- the total observation, left to right -/
def observe : Nat → Whnf → St → Res Obs
  | 0, _, _ => .stuck
  | _, .lit b, s => .ok (.lit b) s
  | f+1, .pair p q, s => (force f p s).bind fun w s => (observe f w s).bind fun a s =>
      (force f q s).bind fun w s => (observe f w s).bind fun b s => .ok (.pair a b) s
def run (t : Tm) (ks : List Bool) : Res Obs := (eval 50 t [] {input := ks}).bind (observe 50)
/-- a valid trace: the input is used up exactly -/
def Valid (t : Tm) (ks : List Bool) (v : Obs) : Prop := ∃ s, run t ks = .ok v s ∧ s.input = []
/-- all traces, by asking for one more alternative where a run needs it -/
def traces (t : Tm) : Nat → List Bool → List (Obs × List Ev)
  | 0, _ => []
  | f+1, ks => match run t ks with
    | .ok v s => [(v, s.log.reverse)]
    | .need _ => traces t f (ks ++ [false]) ++ traces t f (ks ++ [true])
    | .stuck => []
def all (t : Tm) := traces t 12 []
def coin (i : Nat) : Tm := .choice i (.lit false) (.lit true)
def zz (i : Nat) : Tm := .choice i (.lit false) (.lit false)
-- the five programs of Q22, with the counts
#eval ([.lit false, zz 1, .letS (coin 1) (.lit false), .letS (coin 1) (.pair (.var 0) (.var 0)), .pair (coin 1) (coin 2)] : List Tm).map fun t => (all t).length
-- one site run twice, against one shared
#eval ([.letN (coin 1) (.pair (.var 0) (.var 0)), .letS (coin 1) (.pair (.var 0) (.var 0))] : List Tm).map all
-- demand: only one component
#eval all (.fst (.pair (coin 1) (coin 2)))
def indep := Tm.pair (zz 1) (zz 2)
def share := Tm.letS (zz 3) (.pair (.var 0) (.var 0))
/-- mutant of `indep` : one event for the two; mutant of `share`: the choice is run at each use -/
def indepM := Tm.letS (zz 1) (.pair (.var 0) (.var 0))
def shareM := Tm.letN (zz 3) (.pair (.var 0) (.var 0))
def P := Tm.pair indep share
def M := Tm.pair indepM shareM
#eval ([indep, share, P, indepM, shareM, M] : List Tm).map fun t => (all t).length
-- the bags agree, and so do the scripts without their sites
#eval (all P).map (·.1) == (all M).map (·.1)
#eval (all P).map (fun x => x.2.map (·.alt)) == (all M).map (fun x => x.2.map (·.alt))
#eval (all P).map (·.2) == (all M).map (·.2)
#eval ((all P)[0]?.map (·.2.map (·.site)), (all M)[0]?.map (·.2.map (·.site)))
end C6
-- the target: the same two by hand
namespace C6T
open KicsLean
abbrev NP := KicsLean.Pair.L KicsLean.N.L KicsLean.N.L
def zz (i : List Nat) : KicsLean.N.L := .choice (.prog i) [0,0] fun | 0 => .zero | 1 => .zero | _ => .fail
def P : Program (KicsLean.Pair.L NP NP) := fun _ _ => .mk (.mk (zz [0,0]) (zz [1,0])) (.mk (zz [1]) (zz [1]))
def M : Program (KicsLean.Pair.L NP NP) := fun _ _ => .mk (.mk (zz [0]) (zz [0])) (.mk (zz [0,1]) (zz [1,1]))
#eval ((searchAt P 4 1000).answers.length, (searchAt M 4 1000).answers.length)
#eval (searchAt P 4 1000).answers.length = 8 ∧ (searchAt P 4 1000).answers.all fun a => a.map.length = 3
end C6T
```
