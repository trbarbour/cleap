import Cleap.Bridge.REP35Fresh
import Cleap.Tests.REP31Links

/-!
# Cleap.Tests.REP35Supply: labels given out by the translation, and what goes wrong without a supply (step REP35)

doc/TASK-LEAN-AFTER-654.md, "REP35"; `Cleap/Bridge/REP35Fresh.lean`; doc/reports/REPORT-REP35.md.

1. REP31's sources without their labels get the same labels back. So six generated queries are one-pass translations.
2. One shared draw against two draws, nested binders, and branches that need different numbers of labels.
3. A translation that doesn't tell a part which labels are taken. It has the right meaning as a source, and a wrong count.
4. The two premises that are left: the result is read, and the node budget sufficed.
-/

namespace Cleap.Tests.REP35Supply

open Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP35
open Cleap.Tests.REP28Guards Cleap.Tests.REP31Links
open KicsLean (ID Supply searchAt)

/-! ## Existing examples -/

/-- **REP31's hand-written labels are those of the supply**, for the six queries and for the example with four draws. -/
theorem same_labels : (erase sameS).label = sameS ∧ (erase chosenS).label = chosenS ∧ (erase readS).label = readS ∧
    (erase neverS).label = neverS ∧ (erase sometimesS).label = sometimesS ∧ (erase lazyS).label = lazyS ∧
    (erase fixedS).label = fixedS := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lift_trans {p : Src 0} (h : (erase p).label = p) (n : Nat) (s : Supply) :
    p.lift (.at s) n nobody = ((erase p).trans (.at s) n nobody 0).1 := by
  rw [Raw.trans_eq]; exact congrArg (fun q : Src 0 => q.lift (.at s) n nobody) h.symm

/-- **Six generated queries are one-pass translations of programs without labels**, at every fuel and supply. This is a fact
about these six. -/
theorem translations_raw (n : Nat) (s : Supply) :
    (same.L n s).toRef = ((erase sameS).trans (.at s) n nobody 0).1 ∧
    (sameChosen.L n s).toRef = ((erase chosenS).trans (.at s) n nobody 0).1 ∧
    (sameRead.L n s).toRef = ((erase readS).trans (.at s) n nobody 0).1 ∧
    (never.L n s).toRef = ((erase neverS).trans (.at s) n nobody 0).1 ∧
    (sometimes.L n s).toRef = ((erase sometimesS).trans (.at s) n nobody 0).1 ∧
    (lazyAnd.L n s).toRef = ((erase lazyS).trans (.at s) n nobody 0).1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := translations n s
  exact ⟨h₁.trans (lift_trans rfl n s), h₂.trans (lift_trans rfl n s), h₃.trans (lift_trans rfl n s),
    h₄.trans (lift_trans rfl n s), h₅.trans (lift_trans rfl n s), h₆.trans (lift_trans rfl n s)⟩

/-! ## Programs -/

/-- The shares of the answers with the value `v`, and their number. -/
def got (r : Raw 0) (budget : Nat) (v : Bool) : Nat × Nat :=
  let l := occurrences REP31.bit v (searchAt r.run 1 budget).answers
  (shares (r.world .top) l, l.length)

def yes {Γ : Nat} : Raw Γ := .lit true
def no {Γ : Nat} : Raw Γ := .lit false
def coin {Γ : Nat} : Raw Γ := .or no yes
/-- `a` and `b` differ. -/
def differs {Γ : Nat} (a b : Raw Γ) : Raw Γ := .test a (.test b no yes) (.test b yes no)

/-- `let x := (false <|> true); x differs from x`. -/
def shared : Raw 0 := .bind coin (differs (.var 0) (.var 0))
/-- `let x := (false <|> true); let y := (false <|> true); x differs from y`. -/
def apart : Raw 0 := .bind coin (.bind coin (differs (.var 1) (.var 0)))

/-- **One shared draw against two draws.** A bit never differs from itself; two bits differ in two of four ways. The theorem
gives the numbers of the search. -/
theorem shared_apart : sites shared.label = [0] ∧ sites apart.label = [0, 1] ∧
    (shared.ways true = 0 ∧ shared.ways false = 2) ∧ (apart.ways true = 2 ∧ apart.ways false = 2) ∧
    (∀ v, shared.ways v = (got shared 20 v).1) ∧ (∀ v, apart.ways v = (got apart 20 v).1) :=
  ⟨rfl, rfl, by decide +kernel, by decide +kernel, Raw.count_ways (by decide) (by decide +kernel),
    Raw.count_ways (by decide) (by decide +kernel)⟩

/-- `apart` with the labels 7 and 3. -/
def marked : Src 0 := .bind (.or 7 ff tt) (.bind (.or 3 ff tt) (.test (.var 1) (.test (.var 0) ff tt) (.test (.var 0) tt ff)))

/-- **Which fresh labels doesn't matter**: other labels and another budget, and the same count for each value. -/
theorem relabelled : marked ≠ apart.label ∧
    ∀ v, (found (marked.world .top) marked 1 50 v).1 = (found (apart.label.world .top) apart.label 1 20 v).1 :=
  ⟨fun h => absurd (congrArg sites h) (by decide),
    count_erase (p := marked) (q := apart.label) (n := 0) (m := 0) (b := 50) (c := 20) rfl (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `let x := (let y := free; let z := (let w := free; w differs from y); z &> (y <|> z)); let u := free; x differs from u`. -/
def nested : Raw 0 :=
  .bind (.bind .free (.bind (.bind .free (differs (.var 0) (.var 1))) (.post (.var 0) (.or (.var 1) (.var 0)))))
    (.bind .free (differs (.var 1) (.var 0)))

/-- **Nested binders**: four draws with the labels 0 to 3, in the order of the text. Of the 16 ways, the 8 in which `z` fails
give nothing. -/
theorem nested_count : nested.label.draws = [(0, 2), (1, 2), (2, 2), (3, 2)] ∧ (nested.outcomes nobody).length = 16 ∧
    nested.ways true = 4 ∧ nested.ways false = 4 ∧ ∀ v, nested.ways v = (got nested 40 v).1 :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, Raw.count_ways (by decide) (by decide +kernel)⟩

/-- `(let x := free; x =:= true) <|> (false <|> true <|> true)`: a branch with a draw and a guard, and one with a single draw
of three alternatives. -/
def uneven : Raw 0 := .or (.bind .free (.eq (.var 0) yes)) (.pick false [true, true])

/-- **Unequal branches**: the second one starts after the last label of the first, which is that of a guard. Each path knows
one branch, and its share counts the draws of the other. -/
theorem uneven_count : sites uneven.label = [0, 1, 2, 3] ∧ uneven.label.draws = [(0, 2), (1, 2), (3, 3)] ∧
    uneven.ways true = 7 ∧ uneven.ways false = 2 ∧ got uneven 20 true = (7, 3) ∧ got uneven 20 false = (2, 1) ∧
    ∀ v, uneven.ways v = (got uneven 20 v).1 :=
  ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    Raw.count_ways (by decide) (by decide +kernel)⟩

/-! ## No supply -/

/-- **The wrong way**: each part starts at the label where the whole starts, so it doesn't know which labels are taken. -/
def restart : {Γ : Nat} → Raw Γ → Nat → Src Γ
  | _, .lit b, _ => .lit b
  | _, .var x, _ => .var x
  | _, .free, k => .free k
  | _, .pick b bs, k => .pick k b bs
  | _, .or a b, k => .or k (restart a (k + 1)) (restart b (k + 1))
  | _, .bind e body, k => .bind (restart e k) (restart body k)
  | _, .test e t f, k => .test (restart e k) (restart t k) (restart f k)
  | _, .eq a b, k => .eq k (restart a (k + 1)) (restart b (k + 1))
  | _, .post a b, k => .post (restart a k) (restart b k)

/-- Its source is right: the same program, and so the same results. The meaning can't show the fault. -/
theorem restart_erase {Γ : Nat} (r : Raw Γ) : ∀ k, erase (restart r k) = r := by
  induction r with
  | lit | var | free | pick => exact fun _ => rfl
  | or a b iha ihb | eq a b iha ihb | post a b iha ihb | bind a b iha ihb =>
    intro k; simp only [restart, erase, iha, ihb]
  | test e t f ihe iht ihf => intro k; simp only [restart, erase, ihe, iht, ihf]

/-- **A label used twice**: two independent draws become one, and the search finds no way to differ, where the source has two.
The premise that `count_ways` no longer asks for is the one that fails. -/
theorem restart_wrong : ¬ (restart apart 0).Fresh ∧ (restart apart 0).ways true = 2 ∧
    found oneBit (restart apart 0) 1 20 true = (0, 0) ∧ found oneBit (restart apart 0) 1 20 false = (2, 2) ∧
    got apart 20 true = (2, 2) := by decide +kernel

/-- REP31's own bad program is one of these, and the supply repairs it. -/
theorem repaired : restart (erase reused) 0 = reused ∧ (erase reused).label = bits2 differ := ⟨rfl, rfl⟩

/-- **Exclusive branches may not share labels either.** Here one label would be a bit in the first branch and a draw with
three alternatives in the second, and no world with one entry for each ID has both. -/
theorem restart_uneven : (restart uneven 0).draws = [(0, 2), (1, 2), (1, 3)] ∧
    ∀ W : World, (W.map Prod.fst).Nodup → ¬ ∀ e ∈ (restart uneven 0).world .top, e ∈ W := by
  refine ⟨rfl, fun W hW h => ?_⟩
  cases size_unique hW (h (.prog [1], 2) (by decide +kernel)) (h (.prog [1], 3) (by decide +kernel))

/-- `(false <|> true) <|> (false <|> true)`. -/
def twins : Raw 0 := .or coin coin
def twoBits : World := [(.prog [0], 2), (.prog [1], 2)]

/-- **With equal sizes the count is still another one.** The tree is linked and both values are found twice, but the smaller
world has four assignments, and the source has eight ways. -/
theorem restart_twins : twins.ways true = 4 ∧ got twins 20 true = (4, 2) ∧
    found twoBits (restart twins 0) 1 20 true = (2, 2) ∧ (∀ n, LinkedTree twoBits ((restart twins 0).lift .top n nobody)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun n => ?_⟩
  refine Src.lift_linked (by decide +kernel) (fun e he => ?_) _ (by decide +kernel) n
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨_, rfl⟩
  · cases List.mem_singleton.mp he; exact ⟨_, rfl⟩

/-- **Where the construction ends: a part that is labelled once and used twice.** Two copies with their labels fixed clash. If
the second starts where the first ended, they don't, and that is what `alloc` does. A `let` isn't a second copy. -/
theorem copies : ¬ (Src.eq 9 (Raw.alloc coin 0).1 (Raw.alloc coin 0).1 : Src 0).Fresh ∧
    (Src.eq 9 (Raw.alloc coin 0).1 (Raw.alloc coin (Raw.alloc (coin (Γ := 0)) 0).2).1 : Src 0).Fresh := by decide

/-! ## The premises that are left -/

/-- **The result must be read.** `let x := free; x` has fresh labels and one open answer, and a reader that must name a bit
says `false` twice. -/
theorem unread : (erase openS).settled = false ∧ (erase openS).label.Fresh ∧ (erase openS).ways true = 1 ∧
    got (erase openS) 20 true = (0, 0) ∧ got (erase openS) 20 false = (2, 1) := by decide +kernel

/-- **The budget must suffice.** After one node the two ways to differ aren't found. The flag says so. -/
theorem too_few : (searchAt apart.run 1 1).flags.budgetCut = true ∧ apart.settled = true ∧
    got apart 1 true = (0, 0) ∧ apart.ways true = 2 := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP35.Raw.trans_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.trans_eq
/-- info: 'Cleap.REP35.Raw.alloc_sites' does not depend on any axioms -/
#guard_msgs in #print axioms Raw.alloc_sites
/-- info: 'Cleap.REP35.Raw.alloc_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms Raw.alloc_fresh
/-- info: 'Cleap.REP35.Raw.alloc_disjoint' depends on axioms: [propext] -/
#guard_msgs in #print axioms Raw.alloc_disjoint
/-- info: 'Cleap.REP35.Raw.erase_alloc' depends on axioms: [propext] -/
#guard_msgs in #print axioms Raw.erase_alloc
/-- info: 'Cleap.REP35.outcomes_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outcomes_erase
/-- info: 'Cleap.REP35.Raw.outcomes_alloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.outcomes_alloc
/-- info: 'Cleap.REP35.Raw.trans_linked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.trans_linked
/-- info: 'Cleap.REP35.Raw.count_ways' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.count_ways
/-- info: 'Cleap.REP35.count_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_erase
/-- info: 'Cleap.Tests.REP35Supply.same_labels' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_labels
/-- info: 'Cleap.Tests.REP35Supply.translations_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms translations_raw
/-- info: 'Cleap.Tests.REP35Supply.shared_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shared_apart
/-- info: 'Cleap.Tests.REP35Supply.relabelled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms relabelled
/-- info: 'Cleap.Tests.REP35Supply.nested_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nested_count
/-- info: 'Cleap.Tests.REP35Supply.uneven_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uneven_count
/-- info: 'Cleap.Tests.REP35Supply.restart_wrong' depends on axioms: [propext] -/
#guard_msgs in #print axioms restart_wrong
/-- info: 'Cleap.Tests.REP35Supply.restart_uneven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms restart_uneven
/-- info: 'Cleap.Tests.REP35Supply.restart_twins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms restart_twins
/-- info: 'Cleap.Tests.REP35Supply.copies' does not depend on any axioms -/
#guard_msgs in #print axioms copies
/-- info: 'Cleap.Tests.REP35Supply.unread' depends on axioms: [propext] -/
#guard_msgs in #print axioms unread
/-- info: 'Cleap.Tests.REP35Supply.too_few' depends on axioms: [propext] -/
#guard_msgs in #print axioms too_few

end Cleap.Tests.REP35Supply
