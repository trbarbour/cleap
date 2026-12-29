import Cleap.Bridge.REP167Read
import Cleap.Tests.REP157Client
import Cleap.Tests.REP167Queries

/-!
# Cleap.Tests.REP167Client: texts read from recursive definitions, and the proofs that go with them (step REP167)

doc/TASK-LEAN-AFTER-1379.md, "REP167"; `Cleap/Bridge/REP167Read.lean`; doc/reports/REPORT-REP167.md.

1. **The four recursions of step REP157**: the reader finds the texts that were written by hand, and the proofs.
2. **More recursions**: arguments that change places, arguments that are bound first, two draws in one step, no argument.
3. **An unknown number**, pointwise: the fuel of the self-call, a cut, a real failure.
4. Known numbers: the search against the meaning of the text.
5. The controls: the text of another definition, and definitions outside the fragment.
-/

namespace Cleap.Tests.REP167Client

open Cleap.REP157 Cleap.REP167
open Cleap.Tests.REP157Client (walkT bothT onceT gatedT one rows given counts tally worlds at' c x t f)
open Cleap.Tests.REP157Queries Cleap.Tests.REP167Queries
open KicsLean (Supply Valuation)

/-! ## The recursions of step REP157 -/

/-- **The reader finds each text that step REP157 wrote by hand.** -/
theorem same_texts : recursion% walk = walkT ∧ recursion% both = bothT ∧ recursion% once = onceT ∧ recursion% gated = gatedT :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **And it proves that the programs follow them**, at fuel 0 and at every successor. -/
theorem walk_follows : Follows (m := 1) (fun n s x e => walk.L n s x (e 0)) (recursion% walk) := recursion_agreement% walk
theorem both_follows : Follows (m := 1) (fun n s x e => both.L n s x (e 0)) (recursion% both) := recursion_agreement% both
theorem once_follows : Follows (m := 1) (fun n s x e => once.L n s x (e 0)) (recursion% once) := recursion_agreement% once
theorem gated_follows : Follows (m := 1) (fun n s x e => gated.L n s x (e 0)) (recursion% gated) := recursion_agreement% gated

/-! ## More recursions -/

theorem swap_follows : Follows (m := 2) (fun n s x e => swap.L n s (e 0) x (e 1)) (recursion% swap) := recursion_agreement% swap
theorem feed_follows : Follows (m := 1) (fun n s x e => feed.L n s x (e 0)) (recursion% feed) := recursion_agreement% feed
theorem alone_follows : Follows (m := 0) (fun n s x _ => alone.L n s x) (recursion% alone) := recursion_agreement% alone

/-- **The substitution of the arguments.** In a step of `swap` the variables are `y`, `x`, then `a` and `b`. The self-call gets `b`
and `x`, in this order. -/
theorem swap_self : (recursion% swap).step = .bind .free (.bind .free (.post (.test (.var 0) (.var 1) (.var 3))
    (.self rfl fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1))) := rfl

/-- **An argument that isn't a variable is bound first**, and the self-call gets its name. -/
theorem feed_self : (recursion% feed).step = .bind .free (.bind (.bind (.test (.var 0) (.var 1) (.lit false)) (.self rfl fun _ => 0))
    (.bind (.test (.var 0) (.var 1) (.var 2)) (.bind (.lit true) (.inside (.bind (.test (.var 0) (.lit false) (.lit true))
      (.test (.var 2) (.var 0) (.var 1))))))) := rfl

/-! ## An unknown number -/

/-- **What `swap` says for every number `d`, fuel and assignment.** From the fuel `d + 2` on it is the meaning of the text. Before
it is that or `cut`. -/
theorem anySwap_says {σ : Valuation} (hσ : KicsLean.Coherent σ) {d : Nat} (hd : KicsLean.N.L.decode (σ (.prog [0])) = some d)
    (n : Nat) : Says (d + 2 ≤ n) (KicsLean.Bool.L.sem σ (anySwap.L n Supply.root).toRef)
      ((recursion% swap).mean (drawn σ) d (at' 1) fun _ => some true) :=
  swap_follows.unknown hσ hd n (at' 1) (e := fun _ => .true) fun _ => rfl

/-- **The self-call has one unit of fuel less for an unknown number, and the same fuel for a known one.** -/
theorem self_fuel (n : Nat) (i : KicsLean.ID) (y : Num) (s : Supply) (e : Fin 2 → Bit) :
    (recursion% swap).run (n + 1) (.hole i) s e = .choice i [0, 1] (fun
      | 0 => (recursion% swap).run n .zero s e
      | 1 => (recursion% swap).run n (.succ (.hole (.arg 0 i))) s e
      | _ + 2 => .fail) ∧
    (recursion% swap).run (n + 1) (.succ y) s e =
      (recursion% swap).step.run (n + 1) ((recursion% swap).run (n + 1) y) s e ((recursion% swap).base.next 0) := ⟨rfl, rfl⟩

/-- **A cut and a real failure.** The rows are the numbers 0 to 3, and the columns the fuels 0 to 5. With all draws `true` the
number `d` is found at fuel `d + 1` or `d + 2`. With all draws `false`, `swap` fails from 2 on, and that shows at fuel 3, however
large the number is. -/
theorem unknown_rows :
    rows anySwap.L (fun _ => true) = [[c, t, t, t, t, t], [c, c, t, t, t, t], [c, c, c, c, t, t], [c, c, c, c, c, t]] ∧
    rows anySwap.L (fun _ => false) = [[c, t, t, t, t, t], [c, c, f, f, f, f], [c, c, c, x, x, x], [c, c, c, x, x, x]] ∧
    rows anyAlone.L (fun _ => true) = [[c, t, t, t, t, t], [c, c, t, t, t, t], [c, c, c, t, t, t], [c, c, c, c, t, t]] ∧
    rows anyAlone.L (fun _ => false) = [[c, t, t, t, t, t], [c, c, f, f, f, f], [c, c, f, f, f, f], [c, c, f, f, f, f]] := by
  decide +kernel

/-! ## Known numbers -/

abbrev feedPlaces : List KicsLean.Path := [[0], [0, 1], [0, 1, 1]]

/-- **The counts of the search are those of the text**, with a cut at fuel 0. -/
theorem feed_counts : (tally feedPlaces fun d => (recursion% feed).mean d 2 (at' 1) (one (d (.prog [0])))) = (4, 4, 0) ∧
    [0, 1, 2].map (counts feedPlaces feedTwo.L) = [(0, 0, true), (4, 4, false), (4, 4, false)] := by decide +kernel

/-! ## The controls -/

/-- error: recursion_agreement%: the text has a `let` here, with the label 1:
  (Text.self ⋯ fun x => 0).bind ((Text.var 0).post (Text.var 0))
and the generated program has
  KicsLean.ensure.L n (both.G (fun s b0 y => k s y fun x => b0) n (Supply.site 1 s) (e 0) x).toRef
    (both.G (fun s b0 y => k s y fun x => b0) n (Supply.site 2 s) (e 0) x) -/
#guard_msgs in example := recursion_agreement% both for once
/-- error: recursion_agreement%: the text has a `let` here, with the label 1:
  (Text.self ⋯ fun x => 0).bind
    ((Text.free.bind (((Text.var 2).test (Text.var 0) (Text.var 3)).test (Text.var 3) (Text.var 0))).inside.test
      (Text.var 0) (Text.var 1))
and the generated program has
  KicsLean.ensure.L n (Bool.L.toRef x) (gated.G (fun s b0 y => k s y fun x => b0) n (Supply.site 1 s) (e 0) x✝) -/
#guard_msgs in example := recursion_agreement% gated for walk
/-- error: recursion_agreement%: `Cleap.Tests.REP167Queries.swap` has 2 bits as arguments, and `Cleap.Tests.REP157Queries.walk` has 1 -/
#guard_msgs in example := recursion_agreement% swap for walk
/-- error: recursion%: the parameter `m` of `Cleap.Tests.REP167Queries.idle` isn't a bit, its type is
  Std.N -/
#guard_msgs in example := recursion% idle
/-- error: recursion%: `Cleap.Tests.REP167Queries.leap` doesn't begin with a match that is decided by `zero` or `succ` alone:
  match k.succ with
  | Std.N.zero => b
  | Std.N.zero.succ => true
  | k.succ.succ => LogicSkel.Cleap.Tests.REP167Queries.leap k b -/
#guard_msgs in example := recursion% leap
/-- error: recursion%: an equality `=:=` is not in the fragment:
  Logic.unify x b -/
#guard_msgs in example := recursion% equal
/-- error: recursion%: a use of `Cleap.Tests.REP167Queries.alone` is not in the fragment:
  LogicSkel.Cleap.Tests.REP167Queries.alone k -/
#guard_msgs in example := recursion% nested
/-- error: recursion%: `Cleap.Tests.REP157Queries.veiled` doesn't call itself on a smaller number -/
#guard_msgs in example := recursion% veiled
/-- error: recursion_agreement%: the program of `Cleap.Tests.REP167Queries.direct` is itself a match on a parameter, with a body `Cleap.Tests.REP167Queries.direct.G` of its own. There is no rule for that. A `let` in front of the match avoids it -/
#guard_msgs in example := recursion_agreement% calling
/-- error: recursion_agreement%: `Cleap.Tests.REP167Queries.quiet` has no draw, so its program takes no place for labels. There is no rule for that -/
#guard_msgs in example := recursion_agreement% quiet
/-- error: recursion%: `nothing` is not a `@[logic]` definition -/
#guard_msgs in example := recursion% nothing

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP167Client.same_texts' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_texts
/-- info: 'Cleap.Tests.REP167Client.walk_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms walk_follows
/-- info: 'Cleap.Tests.REP167Client.swap_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swap_follows
/-- info: 'Cleap.Tests.REP167Client.feed_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms feed_follows
/-- info: 'Cleap.Tests.REP167Client.alone_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alone_follows
/-- info: 'Cleap.Tests.REP167Client.anySwap_says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms anySwap_says
/-- info: 'Cleap.Tests.REP167Client.unknown_rows' does not depend on any axioms -/
#guard_msgs in #print axioms unknown_rows

end Cleap.Tests.REP167Client
