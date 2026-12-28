import Cleap.Bridge.REP135Read
import Cleap.Tests.REP125Client
import Cleap.Tests.REP135Queries

/-!
# Cleap.Tests.REP135Client: calls with an argument that is shared (step REP135)

doc/TASK-LEAN-AFTER-1201.md (#1258), "REP135"; `Cleap/Bridge/REP135Shared.lean`, `Cleap/Bridge/REP135Read.lean`;
doc/reports/REPORT-REP135.md. The queries are those of `Cleap/Tests/REP135Queries.lean`.

1. Definitions with one input, for every tree: the input used twice, ignored, and beside a draw.
2. Generated callers: the texts of `source%`, the places, and the counts at every place, fuel and budget.
3. One result used twice against two calls.
4. A callee whose draw gets the name of the argument's draw: refused, and what it would count.
5. A definition that is its own match, where the fuel shows. What else is refused, with the messages.
-/

namespace Cleap.Tests.REP135Client

open Cleap.REP35 (Raw)
open Cleap.REP51 (bitTy)
open Cleap.REP76 (ofTm ways reads nodes Own Ref)
open Cleap.REP116
open Cleap.REP125 (Stands Laid lay lay_twice)
open Cleap.REP135
open Cleap.Tests.REP125Client (told trail counted layers_all)
open Cleap.Tests.REP135Queries
open KicsLean (Program Supply)

/-! ## Definitions with one input -/

/-- The input is read by two matches under two names. It has no number of its own. -/
theorem twice_takes : Takes (fun n _ x => twice.L n x) (inputText (ofTm (source% twice))) [] 0 := takes% twice
/-- The input is ignored. -/
theorem ignore_takes : Takes (fun n _ x => ignore.L n x) (.lit true) [] 0 := takes% ignore
/-- The input beside a draw of the definition: the only place is that of the draw. -/
theorem fresh_takes : Takes fresh.L (inputText (ofTm (source% fresh))) [[0]] 1 := takes% fresh
/-- The input is passed on, to one definition twice and to another. -/
theorem deep_takes : Takes deep.L (inputText (ofTm (source% deep))) [[0, 0], [0, 1]] 2 := takes% deep
/-- The whole body is a match on the input. -/
theorem flip_takes : Takes (fun n _ x => flip.L n x) (.test (.var 0) (.lit false) (.lit true)) [] 0 := takes% flip
theorem maybe_takes : Takes maybe.L (.test (.var 0) (.or (.lit false) (.lit true)) (.lit false)) [[0]] 1 :=
  takes% maybe

/-- **By hand, from the rules**: the call of any definition with any argument. -/
theorem fresh_of {n : Nat} {s : Supply} {e : Own} {r : Raw 0} {l : List Supply} {k : Nat}
    (h : Written n s e r Cleap.REP31.nobody l 0 k) :
    Written n s (fresh.L n (Supply.site k s) e) (applied (inputText (ofTm (source% fresh))) r) Cleap.REP31.nobody
      (l ++ [[0, k]]) 0 (k + 1) := .apply h (fresh_takes n _)

/-! ## Callers -/

section Callers

abbrev usedTwiceS := ofTm (source% usedTwice)
abbrev unusedS := ofTm (source% unused)
abbrev besideS := ofTm (source% beside)
abbrev oneCallS := ofTm (source% oneCall)
abbrev twoCallsS := ofTm (source% twoCalls)
abbrev twoArgumentsS := ofTm (source% twoArguments)
abbrev directS := ofTm (source% direct)
abbrev nestedS := ofTm (source% nested)
abbrev matchedS := ofTm (source% matched)
abbrev knownS := ofTm (source% known)
abbrev layersS := ofTm (source% layers)

/-- **The generated programs stand for their texts.** -/
theorem usedTwice_stands : Stands usedTwice.L (shared% usedTwice) := sharedStands% usedTwice
theorem unused_stands : Stands unused.L (shared% unused) := sharedStands% unused
theorem beside_stands : Stands beside.L (shared% beside) := sharedStands% beside
theorem oneCall_stands : Stands oneCall.L (shared% oneCall) := sharedStands% oneCall
theorem twoCalls_stands : Stands twoCalls.L (shared% twoCalls) := sharedStands% twoCalls
theorem twoArguments_stands : Stands twoArguments.L (shared% twoArguments) := sharedStands% twoArguments
theorem direct_stands : Stands direct.L (shared% direct) := sharedStands% direct
theorem nested_stands : Stands nested.L (shared% nested) := sharedStands% nested
theorem matched_stands : Stands matched.L (shared% matched) := sharedStands% matched
theorem known_stands : Stands known.L (shared% known) := sharedStands% known
theorem layers_stands : Stands layers.L (shared% layers) := sharedStands% layers

/-- **The places**: the draws of an argument are at the place where the caller has them, once. A call has a number of
its own, behind the places of its definition. -/
theorem places : (shared% usedTwice).places = [[0, 0]] ∧ (shared% unused).places = [[0, 0]] ∧
    (shared% beside).places = [[0, 0], [0, 1]] ∧ (shared% oneCall).places = [[0, 0], [0, 1]] ∧
    (shared% twoCalls).places = [[0, 0], [0, 1], [0, 2]] ∧
    (shared% twoArguments).places = [[0, 0], [0, 1], [0, 2], [0, 3]] ∧
    (shared% nested).places = [[0, 0], [0, 1]] ∧ (shared% matched).places = [[0], [0, 1], [0, 2]] ∧
    (shared% layers).places = [[0], [0, 0, 1], [0, 1, 1], [0, 2]] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (s : Supply) (n : Nat)

/-- **The counts of `true` and `false`**, at every place and positive fuel, with the text of `source%`. The input used
twice is one draw. -/
theorem usedTwice_judged :
    told (usedTwice_stands.judge (o := usedTwiceS) rfl rfl s (n + 1) 3) = (.justified, 1, 1) :=
  layers_all _ _ _ s n (by decide +kernel)
/-- An argument that is ignored counts all the same: `source%` gives two ways, and the program returns after one
node. -/
theorem unused_judged : told (unused_stands.judge (o := unusedS) rfl rfl s (n + 1) 3) = (.justified, 2, 0) :=
  layers_all _ _ _ s n (by decide +kernel)
/-- The argument beside a draw of the definition: two draws. -/
theorem beside_judged : told (beside_stands.judge (o := besideS) rfl rfl s (n + 1) 7) = (.justified, 1, 3) :=
  layers_all _ _ _ s n (by decide +kernel)

/-- **One result used twice, two calls with one argument, and two calls with two arguments** have two, three and four
draws. So the same condition holds in 1 of 4, 1 of 8 and 1 of 16 ways. -/
theorem oneCall_judged : told (oneCall_stands.judge (o := oneCallS) rfl rfl s (n + 1) 7) = (.justified, 1, 3) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem twoCalls_judged : told (twoCalls_stands.judge (o := twoCallsS) rfl rfl s (n + 1) 15) = (.justified, 1, 7) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem twoArguments_judged :
    told (twoArguments_stands.judge (o := twoArgumentsS) rfl rfl s (n + 1) 31) = (.justified, 1, 15) :=
  layers_all _ _ _ s n (by decide +kernel)

/-- Arguments that aren't variables, and two layers. -/
theorem direct_judged : told (direct_stands.judge (o := directS) rfl rfl s (n + 1) 3) = (.justified, 1, 1) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem nested_judged : told (nested_stands.judge (o := nestedS) rfl rfl s (n + 1) 7) = (.justified, 3, 1) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem matched_judged : told (matched_stands.judge (o := matchedS) rfl rfl s (n + 1) 15) = (.justified, 3, 5) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem known_judged : told (known_stands.judge (o := knownS) rfl rfl s (n + 1) 7) = (.justified, 1, 3) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem layers_judged : told (layers_stands.judge (o := layersS) rfl rfl s (n + 1) 31) = (.justified, 1, 15) :=
  layers_all _ _ _ s n (by decide +kernel)

/-- **By running the client**, below the root. -/
theorem judged_runs :
    told (usedTwice_stands.judge (o := usedTwiceS) rfl rfl [7, 4] 1 3) = (.justified, 1, 1) ∧
    told (unused_stands.judge (o := unusedS) rfl rfl [7, 4] 1 3) = (.justified, 2, 0) ∧
    told (unused_stands.judge (o := unusedS) rfl rfl [7, 4] 1 1) = (.justified, 2, 0) ∧
    told (beside_stands.judge (o := besideS) rfl rfl [7, 4] 1 7) = (.justified, 1, 3) ∧
    told (twoCalls_stands.judge (o := twoCallsS) rfl rfl [2] 1 15) = (.justified, 1, 7) ∧
    told (twoArguments_stands.judge (o := twoArgumentsS) rfl rfl [2] 1 31) = (.justified, 1, 15) ∧
    (told (twoCalls_stands.judge (o := twoCallsS) rfl rfl [2] 1 4)).1 = .bounds := by decide +kernel

end Callers

/-! ## One result used twice against two calls -/

/-- **The names tell them apart**: on the way of `true`, one call asks two draws. Two calls ask three, and the shared
argument twice. -/
theorem trails : trail (oneCall.L 1 .root).toRef = [[0, 0], [0, 1]] ∧
    trail (twoCalls.L 1 .root).toRef = [[0, 0], [0, 1], [0, 0], [0, 2]] := by decide +kernel

/-- **The text of the other caller is refused**, by the program and by the kernel. -/
theorem not_mixed : ¬ Stands oneCall.L (shared% twoCalls) ∧ ¬ Stands twoCalls.L (shared% oneCall) := by
  constructor <;> intro h
  · have c := congrArg trail (h 1 .root); revert c; decide +kernel
  · have c := congrArg trail (h 1 .root); revert c; decide +kernel

/-! ## Two draws with one name -/

/-- **No proof gives two numbers one place**, whatever the term and the text. -/
theorem collision_refused {n : Nat} {s : Supply} {t : Own} {Γ : Nat} {r : Raw Γ} {env : Fin Γ → Ref} {p : Supply}
    {k k' : Nat} : ¬ Written n s t r env [p, p] k k' := fun h =>
  (List.nodup_cons.mp h.apart.1).1 List.mem_cons_self

/-- The check of step REP125 for the text of `beside`: its two places are taken, one place for both is refused. -/
theorem lay_beside : (lay (shared% beside).text [[0, 0], [0, 1]]).isSome = true ∧
    (lay (shared% beside).text [[0, 0], [0, 0]]).isNone = true :=
  ⟨by decide +kernel, by rw [lay_twice (by decide)]; rfl⟩

/-- The generated `fresh` at the number `k`, with the generated `bit` at the number 0 for its argument. -/
def besideAt (k : Nat) : Ref := (fresh.L 1 (Supply.site k .root) (Cleap.Tests.REP106Queries.bit.L 1
  (Supply.site 0 .root))).toRef
/-- **Why**: at the number 1 it is `beside`. At the argument's own number the definition's draw has the argument's
name. The count is `exact` all the same, but with 1 and 1, the numbers of `usedTwice`. -/
theorem collapsed_counts : trail (besideAt 1) = trail (beside.L 1 .root).toRef ∧
    counted [[0, 0], [0, 1]] (besideAt 1) = (true, 1, 3) ∧ counted [[0, 0]] (besideAt 0) = (true, 1, 1) := by
  decide +kernel

/-! ## A definition that is its own match -/

/-- The leaves that were cut for want of fuel. -/
def cuts : Ref → Nat
  | .cut => 1
  | .choice _ ars alts => cuts (alts 0) + if ars.length ≤ 1 then 0 else cuts (alts 1)
  | .guard _ _ t => cuts t
  | _ => 0

abbrev lateText : Raw 1 := inputText (ofTm (source% late))

/-- **The limit of the rule for a match on the input**: if a branch of `late` matches again, then at the fuel 1 the
generated program is cut on an unknown, and the text isn't. So the statement is false. -/
theorem late_differs : ¬ Takes late.L lateText [[0]] 1 := fun h => by
  have c := congrArg cuts ((h 1 .root (.hole (Supply.id [7]))).same (.at .root) 0 ⟨rfl, trivial⟩)
  revert c; decide +kernel
/-- **With a name for the input** it is in the fragment. -/
theorem named_takes : Takes named.L (inputText (ofTm (source% named))) [[0]] 1 := takes% named
/-- The client sees the cut: with the fuel 1 the count isn't clean, with the fuel 2 it has 1 and 3. -/
theorem late_counts :
    let c := fun n => Cleap.REP69.count (([[0], [0, 1]] : List Supply).map (·, bitTy)) Cleap.REP31.bit
      (fun m _ => (tooLate.L m .root).toRef) n 15
    (c 1).reply.flags.narrowingCut = true ∧
      ((c 2).reply.flags.narrowingCut, (c 2).exact, (c 2).low true, (c 2).low false) = (false, true, 1, 3) := by
  decide +kernel

/-! ## What is refused -/

/--
info: the whole body of `Cleap.Tests.REP135Queries.late` is a match on its input, and a branch needs fuel. There the
generated program has one unit less than the text. Name the input first: `let y := x`
-/
#guard_msgs (whitespace := lax) in #check_failure (takes% late)
/-- info: `Cleap.Tests.REP135Queries.both` has 2 inputs. At most one is in the fragment -/
#guard_msgs in #check_failure (sharedStands% twoInputs)
/--
info: the text of `Cleap.Tests.REP135Queries.drawBelow` is outside the fragment. Two causes are draws below `<|>` or
`=:=`, and draws in both branches of a match. The draws of a definition count as well
-/
#guard_msgs (whitespace := lax) in #check_failure (sharedStands% drawBelow)
/-- info: `Cleap.Tests.REP135Queries.flip` has an input: use `takes%` -/
#guard_msgs in #check_failure (sharedStands% flip)
/-- info: `Cleap.Tests.REP135Queries.direct` has no input: use `sharedStands%` -/
#guard_msgs in #check_failure (takes% direct)
/-- info: the result of `Cleap.Tests.REP125Queries.light` isn't a bit -/
#guard_msgs in #check_failure (sharedStands% Cleap.Tests.REP125Queries.otherResult)
/--
info: the text has a `let` here:
  ((Raw.var ⟨1, ⋯⟩).bind
        (((Raw.lit false).or (Raw.lit true)).bind
          ((Raw.var ⟨1, ⋯⟩).test ((Raw.var ⟨0, ⋯⟩).test (Raw.lit true) (Raw.lit false)) (Raw.lit false)))).bind
    ((Raw.var ⟨1, ⋯⟩).test ((Raw.var ⟨0, ⋯⟩).test (Raw.lit true) (Raw.lit false)) (Raw.lit false))
and the generated program has
  oneCall.M1.L n (fun x => Bool.L.false)
    (fun x =>
      have d := Bool.L.true;
      oneCall.M2.L n (fun x => Bool.L.false) (fun x => Bool.L.true) d)
    u
-/
#guard_msgs in #check_failure (sharedStands% oneCall for twoCallsS)
/--
info: the text has no call of `Cleap.Tests.REP135Queries.fresh` with the number 1 here:
  (Raw.var ⟨0, ⋯⟩).bind
    ((Raw.var ⟨0, ⋯⟩).bind
      ((Raw.var ⟨1, ⋯⟩).test ((Raw.var ⟨0, ⋯⟩).test (Raw.lit true) (Raw.lit false)) (Raw.lit false)))
and the generated program has
  fresh.L n (Supply.site 1 s) a
-/
#guard_msgs in #check_failure (sharedStands% beside for usedTwiceS)

/-- The call that step REP125 refused. -/
theorem withArgument_stands :
    Stands (fun n _ => Cleap.Tests.REP125Queries.withArgument.L n) (shared% Cleap.Tests.REP125Queries.withArgument) :=
  sharedStands% Cleap.Tests.REP125Queries.withArgument
/-- Calls without arguments are read as in step REP125, with the same text and places. -/
theorem same_three : (shared% Cleap.Tests.REP125Queries.three).text = Cleap.Tests.REP125Client.threeU.text ∧
    (shared% Cleap.Tests.REP125Queries.three).places = Cleap.Tests.REP125Client.threeU.places := ⟨rfl, rfl⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP135.shared_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP135.shared_trans
/-- info: 'Cleap.REP135.Written.apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP135.Written.apply
/-- info: 'Cleap.REP135.ownMatch' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP135.ownMatch
/-- info: 'Cleap.REP135.stands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP135.stands
/-- info: 'Cleap.Tests.REP135Client.layers_judged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms layers_judged
/-- info: 'Cleap.Tests.REP135Client.late_differs' depends on axioms: [propext] -/
#guard_msgs in #print axioms late_differs

end Cleap.Tests.REP135Client
