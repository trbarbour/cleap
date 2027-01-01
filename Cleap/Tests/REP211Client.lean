import Cleap.Bridge.REP211Read
import Cleap.Tests.REP167Queries
import Cleap.Tests.REP200Queries
import Cleap.Tests.REP211Queries

/-!
# Cleap.Tests.REP211Client: definitions that draw pairs, read and compared with their programs (step REP211)

doc/TASK-LEAN-AFTER-1635.md, "REP211"; `Cleap/Bridge/REP211Pairs.lean` and `REP211Read.lean`; doc/reports/REPORT-REP211.md.

1. **`pairUnknown`**, which step REP200 refused: its text, its program and its meaning, for numbers and bits that are there or unknown.
2. Components that are never used, and one that is used twice and shares its draw.
3. Labels and components in the wrong order.
4. **One unit short**, for opening the number, for the joined match and for its caller.
5. What step REP200 reads, and what is refused.
-/

namespace Cleap.Tests.REP211Client

open Cleap.REP211
open Cleap.Tests.REP167Queries Cleap.Tests.REP178Queries Cleap.Tests.REP200Queries Cleap.Tests.REP211Queries
open Cleap.REP76 (Own)
open Cleap.REP157 (Gen numeral Says)
open Cleap.REP178 (Shape)
open KicsLean (ID Supply Valuation Sem GTerm Coherent)

/-! ## An unknown pair -/

abbrev unknownL : Gen 1 := fun n s x e => pairUnknown.L n s x (e 0)

/-- **The text**: the pair takes the label 0 and is opened in the call of `branch`, and the call of the definition itself is at the label 1. -/
theorem unknown_text : (pairs% pairUnknown) = ⟨.var .z, .draw (.pair .bit .bit)
    (.post (.inside (.split .z (.test (.var .z) (.enter (.test (.var (.s .z)) (.leave (.lit true)) (.leave (.lit false)))) (.lit false))))
      (.self rfl fun _ => .s .z))⟩ := rfl

/-- **The program is the text**, at every fuel and place, for all trees as inputs. -/
theorem unknown_follows : Follows unknownL (pairs% pairUnknown) := pairs_agreement% pairUnknown

/-- **What it means**: each step asks for a pair of two `true`, and then the bit is the answer. -/
theorem unknown_mean (σ : Valuation) (d : Nat) (s : Supply) (v : Fin 1 → Option Bool) :
    (pairs% pairUnknown).mean σ 0 s v = v 0 ∧
    (pairs% pairUnknown).mean σ (d + 1) s v = Option.bind (α := Option Bool × Option Bool) (drawnAs σ (.pair .bit .bit) (Supply.idAt 0 s))
      fun p => match p with
        | (some true, some true) => (pairs% pairUnknown).mean σ d (Supply.site 1 s) v
        | _ => none := by
  refine ⟨rfl, ?_⟩
  have self : (fun _ : Fin 1 => v 0) = v := funext fun | 0 => rfl
  show Option.bind (Option.bind (α := Option Bool × Option Bool) (drawnAs σ (.pair .bit .bit) (Supply.idAt 0 s)) _) _ = _
  generalize drawnAs σ (.pair .bit .bit) (Supply.idAt 0 s) = p
  match p with
  | none => rfl
  | some (none, _) => rfl
  | some (some false, _) => rfl
  | some (some true, none) => rfl
  | some (some true, some false) => rfl
  | some (some true, some true) => exact congrArg ((pairs% pairUnknown).mean σ d (Supply.site 1 s)) self

/-- **An unknown number and an unknown bit.** From the fuel `found d` on the program says what the definition means. Below that it says so or is
cut. -/
theorem all_unknown {σ : Valuation} (hσ : Coherent σ) {i j : ID} {d : Nat} {b : Bool} (hd : KicsLean.N.L.decode (σ i) = some d)
    (hb : KicsLean.Bool.L.decode (σ j) = some b) (n : Nat) (s : Supply) :
    Says ((pairs% pairUnknown).found d ≤ n) (KicsLean.Bool.L.sem σ (pairUnknown.L n s (.hole i) (.hole j)).toRef)
      ((pairs% pairUnknown).mean σ d s fun _ => some b) :=
  unknown_follows.unknown hσ hd n s (e := fun _ => .hole j) fun _ => congrArg Sem.ofOption hb

/-- **A number that is there**, and a known bit. -/
theorem all_known {σ : Valuation} (hσ : Coherent σ) (d n : Nat) (b : Bool) (s : Supply) :
    Says ((pairs% pairUnknown).there d ≤ n)
      (KicsLean.Bool.L.sem σ (pairUnknown.L n s (numeral d) (bif b then .true else .false)).toRef)
      ((pairs% pairUnknown).mean σ d s fun _ => some b) :=
  unknown_follows.known hσ d n s (e := fun _ => bif b then .true else .false) fun _ => by cases b <;> rfl

/-- **The unknown as the argument itself.** It is read as if it had a name, which ends with the call. So the programs differ in nothing. -/
theorem drawn_follows : Follows (m := 1) (fun n s x e => pairDrawn.L n s x (e 0)) (pairs% pairDrawn) := pairs_agreement% pairDrawn
theorem drawn_same (σ : Valuation) (d : Nat) (s : Supply) (v : Fin 1 → Option Bool) :
    (pairs% pairDrawn).mean σ d s v = (pairs% pairUnknown).mean σ d s v := by
  induction d generalizing s v with
  | zero => rfl
  | succ d ih => exact congrArg (Option.bind _) (funext fun c => congrArg (fun t => bif c then t else none) (ih (Supply.site 1 s) fun _ => v 0))

/-! ## Components -/

theorem first_follows : Follows (m := 1) (fun n s x e => onlyFirst.L n s x (e 0)) (pairs% onlyFirst) := pairs_agreement% onlyFirst
theorem idle_follows : Follows (m := 1) (fun n s x e => idlePair.L n s x (e 0)) (pairs% idlePair) := pairs_agreement% idlePair
theorem clashing_follows : Follows (m := 1) (fun n s x e => clashing.L n s x (e 0)) (pairs% clashing) := pairs_agreement% clashing
theorem twoPairs_follows : Follows (m := 1) (fun n s x e => twoPairs.L n s x (e 0)) (pairs% twoPairs) := pairs_agreement% twoPairs
theorem both_follows : Follows (m := 1) (fun n s x e => bothOf.L n s x (e 0)) (pairs% bothOf) := pairs_agreement% bothOf
theorem nested_follows : Follows (m := 1) (fun n s x e => nestedPair.L n s x (e 0)) (pairs% nestedPair) := pairs_agreement% nestedPair
theorem half_follows : Follows (m := 1) (fun n s x e => halfKnown.L n s x (e 0)) (pairs% halfKnown) := pairs_agreement% halfKnown

/-- The term of a number. -/
def num : Nat → GTerm
  | 0 => .app 0 []
  | d + 1 => .app 1 [num d]

/-- The number `d` at the place 8. The draws at the label 0 are pairs of `x` and `y`, those at the label 1 pairs of `false` and `true`, and other
bits are `true`. -/
def world (d : Nat) (x y : GTerm) : Valuation := REP37.val fun p =>
  if p = [8] then num d else match p with
    | 0 :: _ => .app 0 [x, y]
    | 1 :: _ => .app 0 [.app 0 [], .app 1 []]
    | _ => .app 1 []

/-- What a program says at the fuel `n` for the unknown number `d` and the bit `true`. -/
def says (σ : Valuation) (q : Gen 1) (n : Nat) : Sem Bool :=
  KicsLean.Bool.L.sem σ (q n Supply.root (.hole (.prog [8])) fun _ => .true).toRef

/-- **A component that isn't used isn't asked for.** It may even be no bit at all. -/
theorem unused : [world 1 (.app 1 []) (.app 7 []), world 1 (.app 7 []) (.app 1 [])].map (fun σ =>
      [says σ (fun n s x e => onlyFirst.L n s x (e 0)) 9, says σ (fun n s x e => onlyLast.L n s x (e 0)) 9]) =
    [[.value true, .fail], [.fail, .value true]] := by decide +kernel

/-- **One component used twice is one draw**: no assignment lets it be `true` and `false`. -/
theorem one_draw (σ : Valuation) (d : Nat) (s : Supply) (v : Fin 1 → Option Bool) : (pairs% clashing).mean σ (d + 1) s v = none := by
  have none' : ∀ p : Option (Option Bool × Option Bool), ((p.bind (·.1)).bind fun c =>
      bif c then ((p.bind fun p => p.1.bind fun b => bif b then some false else some true).bind
        fun c => bif c then (pairs% clashing).mean σ d (Supply.site 1 s) (fun _ => v 0) else none) else none) = none
    | none => rfl
    | some (none, _) => rfl
    | some (some false, _) => rfl
    | some (some true, _) => rfl
  exact none' (drawnAs σ (.pair .bit .bit) (Supply.idAt 0 s))

/-- So the program has no answer for an unknown number above 0, at any fuel. From two pairs there is one. -/
theorem clash_fails {σ : Valuation} (hσ : Coherent σ) {i : ID} {d : Nat} (hd : KicsLean.N.L.decode (σ i) = some (d + 1)) (n : Nat)
    (s : Supply) (b : Bool) : KicsLean.Bool.L.sem σ (clashing.L n s (.hole i) .true).toRef ≠ .value b := by
  have h := clashing_follows.unknown hσ hd n s (e := fun _ => .true) (v := fun _ => some true) fun _ => rfl
  rw [one_draw] at h
  rcases h with h | h
  · exact fun e => by rw [h] at e; cases e
  · exact fun e => by rw [h.2] at e; cases e

theorem two_draws : says (world 1 (.app 1 []) (.app 1 [])) (fun n s x e => twoPairs.L n s x (e 0)) 9 = .value true := by decide +kernel

/-! ## Labels in the wrong order -/

/-- error: pairs_agreement%: the text has a `let` here, with the label 0:
  Text.free.bind
    (Text.draw (Shape.bit.pair Shape.bit) ((Text.var REP178.Var.z.s).post (Text.self ⋯ fun x => REP178.Var.z.s.s)))
and the generated program has
  let _p := KicsLean.NonDet.hole (Supply.idAt 0 s);
  let x_1 := KicsLean.NonDet.hole (Supply.idAt 1 s);
  KicsLean.ensure.L n x_1.toRef (idlePair.G (fun s b0 y => k s y fun x => b0) n (Supply.site 2 s) (e 0) x) -/
#guard_msgs in example := pairs_agreement% idlePair for idleLast
/-- error: pairs_agreement%: the text has the joined match of `Cleap.Tests.REP211Queries.last` here, with the label 1:
  (Text.placed (REP178.Text.split REP178.Var.z (REP178.Text.var REP178.Var.z.s))
      (Args.cons (Arg.var REP178.Var.z) Args.nil)).inside
and the generated program has
  first.L n (KicsLean.NonDet.hole (Supply.idAt 0 s)) -/
#guard_msgs in example := pairs_agreement% onlyFirst for onlyLast

/-- **The components aren't exchanged**, nor are the labels of the pair and the bit. -/
theorem order_matters : ¬ Follows (m := 1) (fun n s x e => onlyFirst.L n s x (e 0)) (pairs% onlyLast) ∧
    ¬ Follows (m := 1) (fun n s x e => idlePair.L n s x (e 0)) (pairs% idleLast) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun t : Own => KicsLean.Bool.L.sem (world 1 (.app 1 []) (.app 0 [])) t.toRef)
      (h 2 Supply.root (.succ .zero) fun _ => .true)
    exact absurd this (by decide +kernel)
  · have := congrArg (fun t : Own => KicsLean.Bool.L.sem (REP37.val fun p => if p = [1] then .app 1 [] else .app 0 []) t.toRef)
      (h 2 Supply.root (.succ .zero) fun _ => .true)
    exact absurd this (by decide +kernel)

/-! ## One unit short -/

/-- All draws at the label 0 are pairs, with a pair in them for `nestedPair`. -/
def deepWorld (d : Nat) : Valuation := world d (.app 0 [.app 1 [], .app 1 []]) (.app 1 [])

/-- How many of the fuels from 0 on are too small, for a number that is there and for an unknown one. -/
def short (σ : Nat → Valuation) (q : Gen 1) (open' : Bool) (d : Nat) : Nat := ((List.range 8).takeWhile fun n =>
  KicsLean.Bool.L.sem (σ d) (q n Supply.root (if open' then .hole (.prog [8]) else numeral d) fun _ => .true).toRef == .cut).length

/-- **What the text costs is what the program needs**, for the numbers 0 to 2. An unknown pair takes one unit more than one that is written out, and
a pair in a pair one more again. -/
theorem one_short :
    (let u (d : Nat) := world d (.app 1 []) (.app 1 [])
     [(u, unknownL, pairs% pairUnknown), (u, fun n s x e => onlyFirst.L n s x (e 0), pairs% onlyFirst),
      (u, fun n s x e => bothOf.L n s x (e 0), pairs% bothOf), (deepWorld, fun n s x e => nestedPair.L n s x (e 0), pairs% nestedPair),
      (u, fun n s x e => halfKnown.L n s x (e 0), pairs% halfKnown)].all fun (σ, q, r) => [0, 1, 2].all fun d =>
        short σ q false d == r.there d && short σ q true d == r.found d) = true ∧
    [pairs% pairUnknown, pairs% pairDeep, pairs% onlyFirst, pairs% bothOf, pairs% nestedPair, pairs% halfKnown].map
      (fun r => (r.step.costs, r.found 1)) =
      [((3, 0), 4), ((2, 0), 3), ((1, 0), 2), ((1, 0), 2), ((3, 0), 4), ((2, 0), 3)] := by decide +kernel

/-- **The fuels apart.** In a row `l` constructors of the unknown number 1 can be opened, and the matches have 0 to 3 units. -/
theorem apart_short : [0, 1, 2, 3].map (fun l => [0, 1, 2, 3].map fun n => KicsLean.Bool.L.sem (world 1 (.app 1 []) (.app 1 []))
      ((pairs% pairUnknown).open' (fun _ => (n, 0)) l (.hole (.prog [8])) Supply.root fun _ => .true).toRef) =
    [[.cut, .cut, .cut, .cut], [.cut, .cut, .cut, .cut], [.cut, .cut, .cut, .value true], [.cut, .cut, .cut, .value true]] := by decide +kernel

/-- The match of `twiceLet` on the pair at the label 0, without the `enter` in front. So its caller has a fuel of its own. -/
def inner : Text false 1 [.pair .bit .bit] :=
  .split .z (.test (.var .z) (.leave (.enter (.test (.var (.s .z)) (.leave (.lit true)) (.leave (.lit false))))) (.leave (.lit false)))

/-- **The joined match and its caller.** It needs two units for the pair and its component, and one of the caller for the other component. In a row
the joined match has `n` units, and its caller has 0 to 2. -/
theorem caller_short : Text.placed (joined% twiceLet) (.cons (.var .z) .nil) = .enter inner ∧ inner.costs = (2, 1) ∧
    [0, 1, 2, 3].map (fun n => [0, 1, 2].map fun o => KicsLean.Bool.L.sem (world 0 (.app 1 []) (.app 1 []))
      (inner.run (fun _ _ => .fail) n o Supply.root (.cons (a := .pair .bit .bit) (.hole (.prog [0])) .nil) 0).toRef) =
    [[.cut, .cut, .cut], [.cut, .cut, .cut], [.cut, .value true, .value true], [.cut, .value true, .value true]] :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

/-! ## What step REP200 reads -/

theorem deep_follows : Follows (m := 1) (fun n s x e => callingDeep.L n s x (e 0)) (pairs% callingDeep) := pairs_agreement% callingDeep
theorem three_follows : Follows (m := 2) (fun n s x e => pairThree.L n s (e 0) x (e 1)) (pairs% pairThree) := pairs_agreement% pairThree
theorem swap_follows : Follows (m := 2) (fun n s x e => swap.L n s (e 0) x (e 1)) (pairs% swap) := pairs_agreement% swap
theorem feed_follows : Follows (m := 1) (fun n s x e => feed.L n s x (e 0)) (pairs% feed) := pairs_agreement% feed

/-- **Its definitions have the same costs here.** -/
theorem same_costs :
    ((pairs% callingDeep).step.costs, (pairs% pairDeep).step.costs, (pairs% pairThree).step.costs, (pairs% feed).step.costs) =
      ((fuels% callingDeep).step.costs, (fuels% pairDeep).step.costs, (fuels% pairThree).step.costs, (fuels% feed).step.costs) ∧
    (pairs% pairDeep) = (pairs% callingDeep) := ⟨by decide +kernel, rfl⟩

/-! ## What is refused -/

/-- error: pairs%: a match that isn't on one bit:
  match p with
  | (c, snd) => c -/
#guard_msgs in example := pairs% opensItself
/-- error: pairs%: the name `p` is neither a bit nor an unknown made of bits and pairs:
  (x, b) -/
#guard_msgs in example := pairs% namedPair
/-- error: joined%: the parameter `n` isn't made of bits and pairs:
  Std.N -/
#guard_msgs in example := pairs% callsNumber
/-- error: pairs_agreement%: the text has a `let` here, with the label 0:
  Text.free.bind
    ((Text.var REP178.Var.z).post
      ((Text.self ⋯ fun x => REP178.Var.z.s).bind
        (Text.placed
            (REP178.Text.split REP178.Var.z
              (REP178.Text.test REP178.Var.z
                (REP178.Text.test REP178.Var.z.s (REP178.Text.lit true).leave (REP178.Text.lit false).leave).enter
                (REP178.Text.lit false)))
            (Args.cons ((Arg.var REP178.Var.z.s.s).pair (Arg.var REP178.Var.z)) Args.nil)).inside))
and the generated program has
  let p := KicsLean.NonDet.hole (Supply.idAt 0 s);
  KicsLean.ensure.L n (branch.L n p).toRef (pairUnknown.G (fun s b0 y => k s y fun x => b0) n (Supply.site 1 s) (e 0) x) -/
#guard_msgs in example := pairs_agreement% pairUnknown for pairDeep

open Lean in
/-- **A refusal leaves nothing behind.** -/
elab "nothing_stays" : command => Elab.Command.liftTermElabM do
  let count := return (← getEnv).constants.map₂.toList.length
  let before ← count
  let tries : List (Name × Name) := [(``onlyFirst.L, ``onlyLast.L), (``idlePair.L, ``idleLast.L), (``pairUnknown.L, ``pairDeep.L),
    (``clashing.L, ``twoPairs.L),
    (``opensItself.L, ``opensItself.L)]
  for (f, g) in tries do
    let failed ← try discard (agreement f.getPrefix g.getPrefix); pure false catch _ => pure true
    unless failed && (← count) == before do throwError "something stayed"
  logInfo m!"{tries.length} refused, nothing stays"

/-- info: 5 refused, nothing stays -/
#guard_msgs in nothing_stays

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP211.Text.placed_run' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP211.Text.placed_run
/-- info: 'Cleap.REP211.ref_inj' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP211.ref_inj
/-- info: 'Cleap.REP211.Rec.follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP211.Rec.follows
/-- info: 'Cleap.REP211.Text.says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP211.Text.says
/-- info: 'Cleap.REP211.Rec.open_says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP211.Rec.open_says
/-- info: 'Cleap.REP211.Follows.unknown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP211.Follows.unknown
/-- info: 'Cleap.REP211.Follows.known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP211.Follows.known
/-- info: 'Cleap.Tests.REP211Client.unknown_text' does not depend on any axioms -/
#guard_msgs in #print axioms unknown_text
/-- info: 'Cleap.Tests.REP211Client.unknown_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unknown_follows
/-- info: 'Cleap.Tests.REP211Client.unknown_mean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unknown_mean
/-- info: 'Cleap.Tests.REP211Client.all_unknown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_unknown
/-- info: 'Cleap.Tests.REP211Client.all_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_known
/-- info: 'Cleap.Tests.REP211Client.clash_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms clash_fails
/-- info: 'Cleap.Tests.REP211Client.unused' depends on axioms: [propext] -/
#guard_msgs in #print axioms unused
/-- info: 'Cleap.Tests.REP211Client.order_matters' depends on axioms: [propext] -/
#guard_msgs in #print axioms order_matters
/-- info: 'Cleap.Tests.REP211Client.one_short' depends on axioms: [propext] -/
#guard_msgs in #print axioms one_short
/-- info: 'Cleap.Tests.REP211Client.apart_short' depends on axioms: [propext] -/
#guard_msgs in #print axioms apart_short
/-- info: 'Cleap.Tests.REP211Client.caller_short' does not depend on any axioms -/
#guard_msgs in #print axioms caller_short
/-- info: 'Cleap.Tests.REP211Client.three_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_follows
/-- info: 'Cleap.Tests.REP211Client.same_costs' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_costs

end Cleap.Tests.REP211Client
