import Cleap.Bridge.REP146Read
import Cleap.Tests.REP125Client
import Cleap.Tests.REP135Queries
import Cleap.Tests.REP146Queries

/-!
# Cleap.Tests.REP146Client: calls with two shared arguments (step REP146)

doc/TASK-LEAN-AFTER-1258.md (#1314), "REP146"; `Cleap/Bridge/REP146Inputs.lean`, `Cleap/Bridge/REP146Read.lean`;
doc/reports/REPORT-REP146.md. The queries are those of `Cleap/Tests/REP146Queries.lean`.

1. Definitions with two and three inputs, for all trees.
2. Generated callers: the places, and the counts at every place, fuel and budget.
3. The order of the arguments, and a second argument read in the wrong scope (capture).
4. Two draws with one name (collision).
5. A definition that is its own match and whose branches use fuel: the least fuel, and that it is the least.
-/

namespace Cleap.Tests.REP146Client

open Cleap.REP31 (push nobody)
open Cleap.REP35 (Raw)
open Cleap.REP76 (ofTm ways reads nodes Own Ref)
open Cleap.REP116 Cleap.REP125 Cleap.REP135 Cleap.REP146
open Cleap.Tests.REP125Client (told trail counted layers_all)
open Cleap.Tests.REP146Queries
open KicsLean (Program Supply)

/-! ## Definitions with several inputs -/

/-- The match is on the first input, whose variable is the second to last. -/
theorem and_takes : Takes₂ 0 (fun n _ x y => and.L n x y) (.test (.var 1) (.var 0) (.lit false)) [] 0 := inputs% and
/-- The match is on the second input. -/
theorem less_takes : Takes₂ 0 (fun n _ x y => less.L n x y) (.test (.var 0) (.lit false) (.var 1)) [] 0 :=
  inputs% less
/-- Both inputs beside a draw of the definition: the only place is that of the draw. -/
theorem fresh_takes : Takes₂ 0 fresh.L (inputsText (ofTm (source% fresh))) [[0]] 1 := inputs% fresh
/-- One input is ignored, and the other one is read twice. -/
theorem again_takes : Takes₂ 0 (fun n _ x y => again.L n x y) (inputsText (ofTm (source% again))) [] 0 :=
  inputs% again
/-- The inputs are passed on in the other order. -/
theorem deep_takes : Takes₂ 0 deep.L (inputsText (ofTm (source% deep))) [[0, 0]] 1 := inputs% deep
/-- **Three inputs** need no other rule. -/
theorem three_takes (n : Nat) (s : Supply) (x y z : Own) : Written n s (three.L n x y z)
    (inputsText (ofTm (source% three))) (push z.toRef (two x.toRef y.toRef)) [] 0 0 :=
  (inputs% three) n s x y z (Nat.zero_le n)

/-- **By hand, from the rules**: the call of `fresh` with any two arguments, where the second one may use the first. -/
theorem fresh_of {n : Nat} {s : Supply} {a : Own} {b : Own → Own} {ra : Raw 0} {rb : Raw 1} {l₁ l₂ : List Supply}
    {k₁ k₂ : Nat} (ha : Written n s a ra nobody l₁ 0 k₁)
    (hb : ∀ x : Own, Written n s (b x) rb (push x.toRef nobody) l₂ k₁ k₂) :
    Written n s (fresh.L n (Supply.site k₂ s) a (b a)) (applied₂ (inputsText (ofTm (source% fresh))) ra rb) nobody
      (l₁ ++ (l₂ ++ [[0, k₂]])) 0 (k₂ + 1) := .apply₂ ha hb fun x y => fresh_takes n _ x y (Nat.zero_le n)

/-! ## Callers -/

section Callers

abbrev sameS := ofTm (source% same)
abbrev independentS := ofTm (source% independent)
abbrev directS := ofTm (source% direct)
abbrev oppositeS := ofTm (source% opposite)
abbrev orderedS := ofTm (source% ordered)
abbrev swappedS := ofTm (source% swapped)
abbrev besideS := ofTm (source% beside)
abbrev besideSameS := ofTm (source% besideSame)
abbrev unreadS := ofTm (source% unread)
abbrev layersS := ofTm (source% layers)
abbrev threeArgsS := ofTm (source% threeArgs)

/-- **The generated programs stand for their texts**, at every fuel. -/
theorem same_from : From same.L (passes% same) 0 := passesFrom% same
theorem independent_from : From independent.L (passes% independent) 0 := passesFrom% independent
theorem direct_from : From direct.L (passes% direct) 0 := passesFrom% direct
theorem opposite_from : From opposite.L (passes% opposite) 0 := passesFrom% opposite
theorem ordered_from : From ordered.L (passes% ordered) 0 := passesFrom% ordered
theorem swapped_from : From swapped.L (passes% swapped) 0 := passesFrom% swapped
theorem beside_from : From beside.L (passes% beside) 0 := passesFrom% beside
theorem besideSame_from : From besideSame.L (passes% besideSame) 0 := passesFrom% besideSame
theorem unread_from : From unread.L (passes% unread) 0 := passesFrom% unread
theorem layers_from : From layers.L (passes% layers) 0 := passesFrom% layers
theorem threeArgs_from : From threeArgs.L (passes% threeArgs) 0 := passesFrom% threeArgs

/-- **The places**: the draws of an argument are at the caller's place for them, once. The call's number comes after
those of both arguments. -/
theorem places : (passes% same).places = [[0, 0]] ∧ (passes% independent).places = [[0, 0], [0, 1]] ∧
    (passes% direct).places = [[0, 0], [0, 1]] ∧ (passes% opposite).places = [[0, 0]] ∧
    (passes% beside).places = [[0, 0], [0, 1], [0, 2]] ∧ (passes% besideSame).places = [[0, 0], [0, 1]] ∧
    (passes% layers).places = [[0], [0, 1], [0, 0, 2]] ∧ (passes% threeArgs).places = [[0, 0], [0, 1]] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (s : Supply) (n : Nat)

/-- **The counts of `true` and `false`**, at every place and positive fuel, with the text of `source%`. One argument
used twice is one draw, and independent draws are two. -/
theorem same_judged : told ((from_zero.mp same_from).judge (o := sameS) rfl rfl s (n + 1) 3) = (.justified, 1, 1) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem independent_judged :
    told ((from_zero.mp independent_from).judge (o := independentS) rfl rfl s (n + 1) 7) = (.justified, 1, 3) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem direct_judged :
    told ((from_zero.mp direct_from).judge (o := directS) rfl rfl s (n + 1) 7) = (.justified, 1, 3) :=
  layers_all _ _ _ s n (by decide +kernel)
/-- **The second argument refers to the first binding**, so the two are never true together. -/
theorem opposite_judged :
    told ((from_zero.mp opposite_from).judge (o := oppositeS) rfl rfl s (n + 1) 3) = (.justified, 0, 2) :=
  layers_all _ _ _ s n (by decide +kernel)
/-- **The order of the arguments.** -/
theorem ordered_judged :
    told ((from_zero.mp ordered_from).judge (o := orderedS) rfl rfl s (n + 1) 7) = (.justified, 1, 3) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem swapped_judged :
    told ((from_zero.mp swapped_from).judge (o := swappedS) rfl rfl s (n + 1) 7) = (.justified, 0, 4) :=
  layers_all _ _ _ s n (by decide +kernel)
/-- **A draw of the definition's own** is a third draw beside two arguments, and a second one beside one. -/
theorem beside_judged :
    told ((from_zero.mp beside_from).judge (o := besideS) rfl rfl s (n + 1) 15) = (.justified, 1, 7) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem besideSame_judged :
    told ((from_zero.mp besideSame_from).judge (o := besideSameS) rfl rfl s (n + 1) 7) = (.justified, 1, 3) :=
  layers_all _ _ _ s n (by decide +kernel)
/-- An argument that is never read counts all the same. -/
theorem unread_judged :
    told ((from_zero.mp unread_from).judge (o := unreadS) rfl rfl s (n + 1) 7) = (.justified, 2, 2) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem layers_judged :
    told ((from_zero.mp layers_from).judge (o := layersS) rfl rfl s (n + 1) 15) = (.justified, 1, 7) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem threeArgs_judged :
    told ((from_zero.mp threeArgs_from).judge (o := threeArgsS) rfl rfl s (n + 1) 7) = (.justified, 1, 3) :=
  layers_all _ _ _ s n (by decide +kernel)

/-- **By running the client**, below the root. With too small a budget the answer is `bounds`. -/
theorem judged_runs :
    told ((from_zero.mp opposite_from).judge (o := oppositeS) rfl rfl [7, 4] 1 3) = (.justified, 0, 2) ∧
    told ((from_zero.mp ordered_from).judge (o := orderedS) rfl rfl [7, 4] 1 7) = (.justified, 1, 3) ∧
    told ((from_zero.mp beside_from).judge (o := besideS) rfl rfl [2] 1 15) = (.justified, 1, 7) ∧
    told ((from_zero.mp layers_from).judge (o := layersS) rfl rfl [2] 3 15) = (.justified, 1, 7) ∧
    (told ((from_zero.mp beside_from).judge (o := besideS) rfl rfl [2] 1 4)).1 = .bounds := by decide +kernel

end Callers

/-! ## The scope of the second argument -/

/-- `let a := bit; let b := bit; and b a`. The variable `b` is 0 and `a` is 1. Once the first argument is bound, `a` is
2. In the second text the reader forgot that. -/
def rightText : Raw 0 := .bind (.or (.lit false) (.lit true)) (.bind (.or (.lit false) (.lit true))
  (applied₂ (.test (.var 1) (.var 0) (.lit false)) (.var 0) (.var 2)))
def capturedText : Raw 0 := .bind (.or (.lit false) (.lit true)) (.bind (.or (.lit false) (.lit true))
  (applied₂ (.test (.var 1) (.var 0) (.lit false)) (.var 0) (.var 1)))

/-- **Capture would change the counts**: the second argument would be the first one again, 2 and 2 for 1 and 3. -/
theorem captured_counts : (ways (some rightText) true, ways (some rightText) false) = (1, 3) ∧
    (ways (some capturedText) true, ways (some capturedText) false) = (2, 2) := by decide +kernel

/-- **The other order of the arguments isn't the same text**, and neither program stands for the other's. -/
theorem not_mixed : ¬ From ordered.L (passes% swapped) 0 ∧ ¬ From swapped.L (passes% ordered) 0 ∧
    ¬ From same.L (passes% independent) 0 ∧ ¬ From independent.L (passes% same) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  all_goals have c := congrArg trail (h 1 .root (Nat.zero_le 1)); revert c; decide +kernel

/-! ## Two draws with one name -/

/-- The generated `fresh` at the number `k`, with the generated `bit` at the numbers `i` and `j` for its arguments. -/
def freshAt (i j k : Nat) : Ref := (fresh.L 1 (Supply.site k .root) (Cleap.Tests.REP106Queries.bit.L 1
  (Supply.site i .root)) (Cleap.Tests.REP106Queries.bit.L 1 (Supply.site j .root))).toRef

/-- **Collision**: with the numbers 0, 1 and 2 it is `beside`. If the call has the number of an argument, or both
arguments have one number, two draws are one. The count is `exact` all the same, with the wrong numbers. -/
theorem collapsed_counts : trail (freshAt 0 1 2) = trail (beside.L 1 .root).toRef ∧
    counted [[0, 0], [0, 1], [0, 2]] (freshAt 0 1 2) = (true, 1, 7) ∧
    counted [[0, 0], [0, 1]] (freshAt 0 1 1) = (true, 1, 3) ∧
    counted [[0, 0], [0, 1]] (freshAt 0 0 1) = (true, 1, 3) ∧
    counted [[0, 0]] (freshAt 0 0 0) = (true, 1, 1) := by decide +kernel

/-- **No proof gives two numbers one place**, so none of these is `Written` with the text of `beside`. -/
theorem collision_refused {n : Nat} {s : Supply} {t : Own} {Γ : Nat} {r : Raw Γ} {env : Fin Γ → Ref} {p q : Supply}
    {k k' : Nat} : ¬ Written n s t r env [p, q, q] k k' ∧ ¬ Written n s t r env [q, q, p] k k' :=
  ⟨fun h => (List.nodup_cons.mp (List.nodup_cons.mp h.apart.1).2).1 List.mem_cons_self,
    fun h => (List.nodup_cons.mp h.apart.1).1 List.mem_cons_self⟩

/-! ## Two fuels -/

abbrev lateText : Raw 2 := inputsText (ofTm (source% late))

/-- A branch matches again, so two units are enough. A branch that calls such a definition needs one more. -/
theorem late_takes : Takes₂ 2 late.L lateText [[0]] 1 := inputs% late
theorem later_takes : Takes₂ 3 later.L (inputsText (ofTm (source% later))) [[0, 0]] 1 := inputs% later

theorem tooLate_from : From tooLate.L (passes% tooLate) 2 := passesFrom% tooLate
theorem latest_from : From latest.L (passes% latest) 3 := passesFrom% latest

abbrev tooLateS := ofTm (source% tooLate)
abbrev latestS := ofTm (source% latest)

/-- **The judgement from the least fuel on**, at every place: `n + 1 + 1` and `n + 1 + 2` units. -/
theorem tooLate_judged (s : Supply) (n : Nat) :
    told (tooLate_from.judge (o := tooLateS) rfl rfl s n 15) = (.justified, 1, 7) :=
  layers_all tooLate_from.stands _ _ s n (by decide +kernel)
theorem latest_judged (s : Supply) (n : Nat) :
    told (latest_from.judge (o := latestS) rfl rfl s n 15) = (.justified, 1, 7) :=
  layers_all latest_from.stands _ _ s n (by decide +kernel)

/-- It is a judgement about the generated query itself. -/
example (s : Supply) (n : Nat) : Cleap.REP96.Judged (Cleap.REP51.valued ((passes% tooLate).world s)
    (startAt tooLate.L s (n + 1 + 1) Supply.root)) (ways tooLateS) := tooLate_from.judge rfl rfl s n 15

/-- The leaves that were cut for want of fuel. -/
def cuts : Ref → Nat
  | .cut => 1
  | .choice _ ars alts => cuts (alts 0) + if ars.length ≤ 1 then 0 else cuts (alts 1)
  | .guard _ _ t => cuts t
  | _ => 0

/-- **These are the least fuels.** With one unit less the generated programs are cut, and the texts aren't. -/
theorem least : ¬ From tooLate.L (passes% tooLate) 1 ∧ ¬ From latest.L (passes% latest) 2 := by
  constructor <;> intro h
  · have c := congrArg cuts (h 1 .root (Nat.le_refl 1)); revert c; decide +kernel
  · have c := congrArg cuts (h 2 .root (Nat.le_refl 2)); revert c; decide +kernel

/-! ## What is refused -/

/--
info: the text has a `let` here:
  (Raw.var ⟨1, ⋯⟩).bind ((Raw.var ⟨1, ⋯⟩).bind ((Raw.var ⟨1, ⋯⟩).test (Raw.var ⟨0, ⋯⟩) (Raw.lit false)))
and the generated program has
  y
-/
#guard_msgs in #check_failure (passesFrom% ordered for swappedS)
/--
info: the text has `<|>` here:
  (Raw.lit false).or (Raw.lit true)
and the generated program has
  a
-/
#guard_msgs in #check_failure (passesFrom% same for independentS)
/-- info: `Cleap.Tests.REP146Queries.same` has no input: use `passesFrom%` -/
#guard_msgs in #check_failure (inputs% same)
/-- info: `Cleap.Tests.REP146Queries.and` has an input: use `inputs%` -/
#guard_msgs in #check_failure (passesFrom% and)

/-- **The queries of step REP135 with one argument** have the same texts and places. Its query `tooLate`, which was
refused there, needs two units. -/
theorem same_beside :
    (passes% Cleap.Tests.REP135Queries.beside).text = (shared% Cleap.Tests.REP135Queries.beside).text ∧
    (passes% Cleap.Tests.REP135Queries.beside).places = (shared% Cleap.Tests.REP135Queries.beside).places := ⟨rfl, rfl⟩
theorem older_late : From Cleap.Tests.REP135Queries.tooLate.L (passes% Cleap.Tests.REP135Queries.tooLate) 2 :=
  passesFrom% Cleap.Tests.REP135Queries.tooLate

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP135.two_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_trans
/-- info: 'Cleap.REP135.Written.apply₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Written.apply₂
/-- info: 'Cleap.REP135.Written.ownFuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Written.ownFuel
/-- info: 'Cleap.REP135.From.judge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms From.judge
/-- info: 'Cleap.Tests.REP146Client.layers_judged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms layers_judged
/-- info: 'Cleap.Tests.REP146Client.latest_judged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms latest_judged
/-- info: 'Cleap.Tests.REP146Client.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least

end Cleap.Tests.REP146Client
