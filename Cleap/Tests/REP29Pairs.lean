import Cleap.Bridge.REP29Decide
import Cleap.Tests.REP27Env

/-!
# Cleap.Tests.REP29Pairs: pieces that one order alone tells apart (step REP29)

doc/TASK-LEAN-AFTER-588.md; results in doc/reports/REPORT-REP29.md. The environment is `(x₁, (x₂, x₃))`, three bits.
`fields_iff` (`Cleap/Bridge/REP29Fields.lean`) leaves 26 orders of the fields and the result out of 64. This module has
the lists, the check, and the pieces for the orders with at most one field before the result.
`Cleap/Tests/REP29Deep.lean` has those with two, and `Cleap/Tests/REP29Three.lean` the last one and the results.

Each check compares finite trees in the kernel (`Shape.like`), so it covers all runs, without a bound.
-/

namespace Cleap.Tests.REP29Three

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP27Env (toss Fields)

/-! ## The orders -/

abbrev x₁ : Leaf Fields := .fst .bit
abbrev x₂ : Leaf Fields := .snd (.fst .bit)
abbrev x₃ : Leaf Fields := .snd (.snd .bit)

/-- The fields before the result, and those after it. -/
abbrev Order : Type := List (Leaf Fields) × List (Leaf Fields)

/-- The orders in which exactly one field is asked for, after the result. -/
def open_orders : List Order := [([], [x₁]), ([], [x₂]), ([], [x₃])]

/-- The orders that can't be left out. -/
def needed_orders : List Order :=
  [([], []), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]),
    ([x₁], []), ([x₂], []), ([x₃], []),
    ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], [x₁]), ([x₂], [x₃]), ([x₃], [x₁]), ([x₃], [x₂]),
    ([x₁, x₂], []), ([x₁, x₃], []), ([x₂, x₃], []), ([x₁, x₂], [x₃]), ([x₁, x₃], [x₂]), ([x₂, x₃], [x₁]),
    ([x₁, x₂, x₃], [])]

/-- 26 orders of 64, in these two lists; 49 of the 64 have the result. -/
example : (orders Fields).length = 26 ∧ (tests (.pair Fields Bit)).length = 64 ∧
    ((seqs (Leaf.all (.pair Fields Bit)) 4).filter fun g => decide (res ∈ g)).length = 49 := by decide +kernel
theorem two_lists : ∀ o, o ∈ orders Fields ↔ o ∈ needed_orders ++ open_orders := by
  have h₁ : ∀ o ∈ orders Fields, o ∈ needed_orders ++ open_orders := by decide +kernel
  have h₂ : ∀ o ∈ needed_orders ++ open_orders, o ∈ orders Fields := by decide +kernel
  exact fun o => ⟨h₁ o, h₂ o⟩

/-- For two fields the general lists are the eight of step REP27, and for one field three. -/
example : (orders (.pair .bit .bit)).length = 8 ∧ (orders .bit).length = 3 := by decide +kernel

/-! ## Pieces that one order alone tells apart -/

/-- A piece: one free name, the three fields. -/
abbrev Piece : Type := Tm [.shared Fields] Bit

/-- **Only the order `o` tells these two pieces apart.** -/
def OnlyBy (o : Order) (d : Tm [] Fields) (e e' : Piece) : Prop :=
  ∀ q ∈ orders Fields, SameOn d e e' (order q.1 q.2) ↔ q ≠ o

/-- They agree on the orders with `g` before the result, but for the order `o`. If `o` is the shortest of these, the
others are read one by one, each to its end. -/
def othersPass (o : Order) (d : Tm [] Fields) (e e' : Piece) (g : List (Leaf Fields)) : Bool :=
  if (g, []) = o then (afters g).all fun t => decide ((g, t) = o) || sameWhole d e e' g t
  else sameAfter d e e' g ((afters g).filter fun t => !decide ((g, t) = o))

/-- A check of `OnlyBy`. -/
def onlyBy (o : Order) (d : Tm [] Fields) (e e' : Piece) : Bool :=
  !sameWhole d e e' o.1 o.2 && (parts (Leaf.all Fields)).all (othersPass o d e e')

theorem onlyBy_sound {o : Order} {d : Tm [] Fields} {e e' : Piece} (h : onlyBy o d e e' = true) :
    OnlyBy o d e e' := by
  obtain ⟨h₀, h⟩ := Bool.and_eq_true_iff.mp h
  intro q hq
  constructor
  · rintro hs rfl
    rw [sameWhole_iff.mpr hs] at h₀
    cases h₀
  · intro hn
    obtain ⟨g, hg, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    have h := List.all_eq_true.mp h g hg
    unfold othersPass at h
    by_cases ho : (g, []) = o
    · rw [ite_eq_left ho] at h
      have h := List.all_eq_true.mp h t ht
      rw [decide_eq_false hn] at h
      exact sameWhole_iff.mp h
    · rw [ite_eq_right ho] at h
      exact (sameAfter_iff.mp h).2 t (List.mem_filter.mpr ⟨ht, by rw [decide_eq_false hn]; rfl⟩)

/-- Which field plays which role in an example: the fields with the roles `a`, `b` and `c`, in this order. -/
inductive Roles where
  | abc | acb | bac | bca | cab | cba

namespace Roles

/-- An environment, from what the roles stand for. -/
def env {Γ : Ctx} (r : Roles) (a b c : Tm Γ Bit) : Tm Γ Fields := match r with
  | abc => .pair a (.pair b c)
  | acb => .pair a (.pair c b)
  | bac => .pair b (.pair a c)
  | bca => .pair b (.pair c a)
  | cab => .pair c (.pair a b)
  | cba => .pair c (.pair b a)

/-- The first, second and third field, as a piece. -/
abbrev f₁ : Piece := .fst (.var .here)
abbrev f₂ : Piece := .fst (.snd (.var .here))
abbrev f₃ : Piece := .snd (.snd (.var .here))

/-- The field with the role `a`. -/
def a : Roles → Piece
  | abc | acb => f₁
  | bac | cab => f₂
  | bca | cba => f₃
def b : Roles → Piece
  | bac | bca => f₁
  | abc | cba => f₂
  | acb | cab => f₃
def c : Roles → Piece
  | cab | cba => f₁
  | acb | bca => f₂
  | abc | bac => f₃

end Roles

/-- `false`, a result that says nothing. -/
abbrev no {Γ : Ctx} : Tm Γ Bit := .lit false
/-- `c; e`: ask for the bit `c`, ignore it, and go on as `e`. The condition is always false, so that `e` is written
once. (`thenDo` of step REP27 writes it twice, and nested programs grow quickly.) -/
abbrev thenDo {Γ : Ctx} (c e : Tm Γ Bit) : Tm Γ Bit := .ite (.ite c no no) e no
/-- `true` after the bit `c`. -/
abbrev waits {Γ : Ctx} (c : Tm Γ Bit) : Tm Γ Bit := thenDo c (.lit true)
/-- The names of the last three `let`s, the last one first. -/
abbrev p {Γ : Ctx} {a : Ty} : Tm (.shared a :: Γ) a := .var .here
abbrev q {Γ : Ctx} {a b : Ty} : Tm (.shared b :: .shared a :: Γ) a := .var (.there .here)
abbrev s {Γ : Ctx} {a b c : Ty} : Tm (.shared c :: .shared b :: .shared a :: Γ) a := .var (.there (.there .here))

/-! ### The result alone -/

/-- All fields are one coin. A client that asks for any field sees no difference. -/
theorem only_y : OnlyBy ([], []) (.letS toss (.pair p (.pair p p))) (thenDo Roles.f₁ no) no :=
  onlyBy_sound (by decide +kernel)

/-! ### The result, then two fields -/

/-- `c` is a coin `s` that shows nothing. `b` is one of two coins, by `s`, and shows nothing. `a` asks for both coins
and is the first. After `b`, what `a` adds depends on `s`. -/
def pick (r : Roles) : Tm [] Fields := .letS toss (.letS toss (.letS toss
  (r.env (.ite q (thenDo p no) (waits p)) (.ite s (waits q) (waits p)) (waits s))))
/-- Which of the two coins of the piece is `s` doesn't show. -/
def pickOne (r : Roles) : Piece := thenDo r.c (thenDo toss no)
def pickTwo (r : Roles) : Piece := thenDo toss (thenDo r.c no)

theorem only_y_ba : OnlyBy ([], [x₂, x₁]) (pick .abc) (pickOne .abc) (pickTwo .abc) := onlyBy_sound (by decide +kernel)
theorem only_y_ca : OnlyBy ([], [x₃, x₁]) (pick .acb) (pickOne .acb) (pickTwo .acb) := onlyBy_sound (by decide +kernel)
theorem only_y_ab : OnlyBy ([], [x₁, x₂]) (pick .bac) (pickOne .bac) (pickTwo .bac) := onlyBy_sound (by decide +kernel)
theorem only_y_ac : OnlyBy ([], [x₁, x₃]) (pick .bca) (pickOne .bca) (pickTwo .bca) := onlyBy_sound (by decide +kernel)
theorem only_y_cb : OnlyBy ([], [x₃, x₂]) (pick .cab) (pickOne .cab) (pickTwo .cab) := onlyBy_sound (by decide +kernel)
theorem only_y_bc : OnlyBy ([], [x₂, x₃]) (pick .cba) (pickOne .cba) (pickTwo .cba) := onlyBy_sound (by decide +kernel)

/-! ### One field, then the result -/

/-- The environment of `needs_fst` in step REP27, with its second field twice. -/
def twice (r : Roles) : Tm [] Fields := .letS toss (.letS toss
  (r.env (waits q) (thenDo p (waits q)) (thenDo p (waits q))))
def twiceOne (r : Roles) : Piece := thenDo toss (.ite toss (thenDo r.a no) (thenDo r.b no))
def twiceTwo (r : Roles) : Piece := thenDo r.a (.ite toss (thenDo toss no) (thenDo r.b (thenDo toss no)))

theorem only_a_y : OnlyBy ([x₁], []) (twice .abc) (twiceOne .abc) (twiceTwo .abc) := onlyBy_sound (by decide +kernel)
theorem only_b_y : OnlyBy ([x₂], []) (twice .bac) (twiceOne .bac) (twiceTwo .bac) := onlyBy_sound (by decide +kernel)
theorem only_c_y : OnlyBy ([x₃], []) (twice .cba) (twiceOne .cba) (twiceTwo .cba) := onlyBy_sound (by decide +kernel)

/-! ### One field, the result, and one field more -/

/-- `a` and `b` are coins, and `c` waits for the coin of `b`. Once `a` is known, one piece asks for `b` first and the
other last. -/
def around (r : Roles) : Tm [] Fields := .letS toss (.letS toss (r.env (waits q) p (waits p)))
def aroundOne (r : Roles) : Piece := thenDo r.a (thenDo r.b (thenDo toss no))
def aroundTwo (r : Roles) : Piece := thenDo toss (thenDo r.b (thenDo r.a no))

theorem only_a_y_b : OnlyBy ([x₁], [x₂]) (around .abc) (aroundOne .abc) (aroundTwo .abc) :=
  onlyBy_sound (by decide +kernel)
theorem only_a_y_c : OnlyBy ([x₁], [x₃]) (around .acb) (aroundOne .acb) (aroundTwo .acb) :=
  onlyBy_sound (by decide +kernel)
theorem only_b_y_a : OnlyBy ([x₂], [x₁]) (around .bac) (aroundOne .bac) (aroundTwo .bac) :=
  onlyBy_sound (by decide +kernel)
theorem only_b_y_c : OnlyBy ([x₂], [x₃]) (around .cab) (aroundOne .cab) (aroundTwo .cab) :=
  onlyBy_sound (by decide +kernel)
theorem only_c_y_a : OnlyBy ([x₃], [x₁]) (around .bca) (aroundOne .bca) (aroundTwo .bca) :=
  onlyBy_sound (by decide +kernel)
theorem only_c_y_b : OnlyBy ([x₃], [x₂]) (around .cba) (aroundOne .cba) (aroundTwo .cba) :=
  onlyBy_sound (by decide +kernel)

/-! ### Two or three fields before the result

Two pieces `e` and `e'` can be hidden behind a field `i` that waits for a coin of its own. `first i e e'` asks for `i`,
tosses twice, and goes on as `e` or `e'` by the first toss. `last i e e'` tosses twice, goes on by the second toss, and
asks for `i` on the way. If `i` isn't known, both tell `e` from `e'` by the second of three coins. If it is known, one
does so by the first of two coins, and the other by the second. So only a client that asks for `i` before the result
can see what `e` and `e'` do differently. -/

def first (i e e' : Piece) : Piece := thenDo i (.ite toss (thenDo toss e) (thenDo toss e'))
def last (i e e' : Piece) : Piece := thenDo toss (.ite toss (thenDo i e) (thenDo i e'))

/-- Three coins that show nothing. -/
def coins : Tm [] Fields := .pair (waits toss) (.pair (waits toss) (waits toss))
end Cleap.Tests.REP29Three
