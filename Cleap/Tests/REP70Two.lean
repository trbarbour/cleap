import Cleap.Bridge.REP70Few
import Cleap.Tests.REP27Env

/-!
# Cleap.Tests.REP70Two: two fields and two environments, which tests decide (step REP70)

doc/TASK-LEAN-AFTER-811.md; results in doc/reports/REPORT-REP70.md. Two programs, each an environment `x` of two bits
and a piece that gives a bit `y`. The candidate tests are the 15 orders of some of `x₁`, `x₂` and the shared `y`.

* **`which`**: exactly the sets that hit each of 13 groups decide every client. For each group there are two programs
  that only its tests tell apart (`apart`).
* **`least_ten`**: so ten tests are enough, and no fewer decide. Step REP60 needs eleven.
* **`minimal`**: a set decides exactly if it has all tests of one of six sets.
-/

namespace Cleap.Tests.REP70Two

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv (order parts afters rest tailsAt passes passes_iff Meets)
open Cleap.Trace.Obs.Coins.Any.Chain (Decides IsOrder decides_iff)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₁ x₂ toss thenDo waits oneCoin c resultThen)

/-! ## The tests -/

/-- What a test asks for, in this order. -/
abbrev Asks : Type := List (Leaf (.pair Bits Bit))

abbrev f₁ : Leaf Bits := .fst .bit
abbrev f₂ : Leaf Bits := .snd .bit
abbrev a : Leaf (.pair Bits Bit) := .fst f₁
abbrev b : Leaf (.pair Bits Bit) := .fst f₂
abbrev y : Leaf (.pair Bits Bit) := .snd .bit

/-- **The candidates**: some of the three bits, each once, in any order. -/
def candidates : List Asks :=
  [[a], [b], [a, b], [b, a], [y], [a, y], [y, a], [b, y], [y, b],
    [a, b, y], [a, y, b], [b, a, y], [b, y, a], [y, a, b], [y, b, a]]

/-- They are all tests of a value with these three bits. -/
theorem all_candidates : ∀ s, s ∈ candidates ↔ s ≠ [] ∧ s ∈ seqs (Leaf.all (.pair Bits Bit)) 3 := by
  have h₁ : ∀ s ∈ candidates, s ≠ [] ∧ s ∈ seqs (Leaf.all (.pair Bits Bit)) 3 := by decide +kernel
  have h₂ : ∀ s ∈ seqs (Leaf.all (.pair Bits Bit)) 3, s ≠ [] → s ∈ candidates := by decide +kernel
  exact fun s => ⟨h₁ s, fun h => h₂ s h.2 h.1⟩

/-- **A set of tests decides**: programs that agree in these tests agree for every client, of either kind. -/
def Decides₂ (S : List Asks) : Prop :=
  ∀ (d d' : Tm [] Bits) (e e' : Piece), (∀ s ∈ S, On d d' e e' s) → Same₂ d d' e e'

/-- **What a set needs**: a test of each group. -/
def groups : List (List Asks) :=
  [[[a]], [[b]], [[a, b], [b, a]], [[a, b], [a, b, y]], [[b, a], [b, a, y]], [[y]],
    [[a, y]], [[b, y]], [[a, y, b]], [[b, y, a]], [[a, b, y], [b, a, y]],
    [[y, a], [y, a, b], [y, b, a]], [[y, b], [y, a, b], [y, b, a]]]

def Hits (S : List Asks) : Prop := ∀ g ∈ groups, ∃ s ∈ S, s ∈ g

/-! ## Enough -/

/-- A family for a common environment: with the fields in one order before the result, and one of the ways to ask for
fields after it. -/
def family (full : List (Leaf Bits)) (tail : List (List (Leaf Bits))) : List (List (Leaf Bits) × List (Leaf Bits)) :=
  [([], []), ([f₁], []), ([f₁], [f₂]), ([f₂], []), ([f₂], [f₁]), (full, [])] ++ tail.map ([], ·)

def tails : List (List (List (Leaf Bits))) := [[[f₁, f₂]], [[f₂, f₁]], [[f₁], [f₂]]]

theorem family_decides : ∀ t ∈ tails, Decides (family [f₁, f₂] t) := by
  have h₁ : ∀ t ∈ tails, ∀ o ∈ family [f₁, f₂] t, o.1 ∈ parts (Leaf.all Bits) ∧ o.2.Nodup ∧ ∀ l ∈ o.2, l ∉ o.1 := by
    decide +kernel
  have h₂ : ∀ t ∈ tails, ∀ g ∈ parts (Leaf.all Bits),
      passes (tailsAt (family [f₁, f₂] t) g) (afters g) (rest g) = true := by
    decide +kernel
  exact fun t ht => (decides_iff fun o ho => ⟨(h₁ t ht o ho).1, (h₁ t ht o ho).2.1, (h₁ t ht o ho).2.2⟩).mpr
    fun g hg => passes_iff.mp (h₂ t ht g hg)

theorem one_changed : ∀ t ∈ tails, ∀ o ∈ family [f₁, f₂] t, o ∉ family [f₂, f₁] t → o = ([f₁, f₂], []) := by
  decide +kernel

/-- The other order before the result does as well. -/
theorem family_turned {t : List (List (Leaf Bits))} (ht : t ∈ tails) : Decides (family [f₂, f₁] t) :=
  fun d e e' h => family_decides t ht d e e' fun o ho => by
    by_cases hf : o ∈ family [f₂, f₁] t
    · exact h o hf
    · cases one_changed t ht o ho hf
      exact FieldsEnv.before (g := [f₂, f₁]) (by decide) (by decide)
        (h ([f₂, f₁], []) (List.mem_append_left _ (by decide)))

/-- The orders of the two fields alone. -/
theorem orders_alone : ∀ g : List (Leaf Bits), g.Nodup → g ≠ [] → g ∈ [[f₁], [f₂], [f₁, f₂], [f₂, f₁]] := by
  have h : ∀ g ∈ seqs (Leaf.all Bits) 2, g ≠ [] → g ∈ [[f₁], [f₂], [f₁, f₂], [f₂, f₁]] := by decide +kernel
  exact fun g hn => h g (mem_seqs Leaf.mem_all hn (length_le_of_nodup hn fun x _ => x.mem_all))

/-- **The six sets**, each by the order of both fields alone, the order before the result, and the orders after it. -/
def six (turned : Bool) (tail : List (List (Leaf Bits))) : List Asks :=
  [[a], [b], cond turned [b, a] [a, b], [y], [a, y], [a, y, b], [b, y], [b, y, a],
    cond turned [a, b, y] [b, a, y]] ++ tail.map fun t => y :: t.map .fst

theorem both_in : (∀ l : Leaf Bits, l ∈ [f₁, f₂]) ∧ ∀ l : Leaf Bits, l ∈ [f₂, f₁] :=
  ⟨fun | .fst .bit => by decide | .snd .bit => by decide, fun | .fst .bit => by decide | .snd .bit => by decide⟩

/-- **Each of the six decides.** -/
theorem six_decide (turned : Bool) {t : List (List (Leaf Bits))} (ht : t ∈ tails) : Decides₂ (six turned t) := by
  intro d d' e e' h
  have tail : ∀ o ∈ t.map (([] : List (Leaf Bits)), ·), On d d' e e' (order o.1 o.2) := fun o ho => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
    exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
  have fam : ∀ full : List (Leaf Bits), On d d' e e' (order full []) →
      ∀ o ∈ family full t, On d d' e e' (order o.1 o.2) := fun full hf o ho => by
    rcases List.mem_append.mp ho with ho | ho
    · have h := fun s (hs : s ∈ [[a], [b], cond turned [b, a] [a, b], [y], [a, y], [a, y, b], [b, y], [b, y, a],
        cond turned [a, b, y] [b, a, y]]) => h s (List.mem_append_left _ hs)
      revert ho
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact h [y] (by cases turned <;> decide)
      · exact h [a, y] (by cases turned <;> decide)
      · exact h [a, y, b] (by cases turned <;> decide)
      · exact h [b, y] (by cases turned <;> decide)
      · exact h [b, y, a] (by cases turned <;> decide)
      · exact hf
    · exact tail o ho
  have one : On d d' e e' [a] := h [a] (List.mem_append_left _ (by cases turned <;> decide))
  have two : On d d' e e' [b] := h [b] (List.mem_append_left _ (by cases turned <;> decide))
  cases turned with
  | false =>
    refine fewer_envs (G := [[f₁], [f₂], [f₁, f₂]]) (family_turned ht) (fun g hn hne => ?_) (fun g hg => ?_)
      (fam _ (h [b, a, y] (List.mem_append_left _ (by decide))))
    · by_cases hg : g ∈ [[f₁], [f₂], [f₁, f₂]]
      · exact .inl hg
      · have : ∀ g ∈ [[f₁], [f₂], [f₁, f₂], [f₂, f₁]], g ∉ [[f₁], [f₂], [f₁, f₂]] → g = [f₂, f₁] := by decide
        cases this g (orders_alone g hn hne) hg
        exact .inr ⟨both_in.2, List.mem_append_left _ (by decide), [f₁, f₂], by decide, both_in.1⟩
    · revert hg
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · exact one
      · exact two
      · exact h [a, b] (List.mem_append_left _ (by decide))
  | true =>
    refine fewer_envs (G := [[f₁], [f₂], [f₂, f₁]]) (family_decides t ht) (fun g hn hne => ?_) (fun g hg => ?_)
      (fam _ (h [a, b, y] (List.mem_append_left _ (by decide))))
    · by_cases hg : g ∈ [[f₁], [f₂], [f₂, f₁]]
      · exact .inl hg
      · have : ∀ g ∈ [[f₁], [f₂], [f₁, f₂], [f₂, f₁]], g ∉ [[f₁], [f₂], [f₂, f₁]] → g = [f₁, f₂] := by decide
        cases this g (orders_alone g hn hne) hg
        exact .inr ⟨both_in.1, List.mem_append_left _ (by decide), [f₂, f₁], by decide, both_in.2⟩
    · revert hg
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · exact one
      · exact two
      · exact h [b, a] (List.mem_append_left _ (by decide))

/-- A set that hits every group has one of the six. -/
theorem hits_six {S : List Asks} (h : Hits S) : ∃ turned, ∃ t ∈ tails, ∀ s ∈ six turned t, s ∈ S := by
  have one : ∀ {s : Asks}, [s] ∈ groups → s ∈ S := fun hg => by
    obtain ⟨s', hs, hm⟩ := h _ hg
    exact List.mem_singleton.mp hm ▸ hs
  have two : ∀ {s t : Asks}, [s, t] ∈ groups → s ∈ S ∨ t ∈ S := fun hg => by
    obtain ⟨s', hs, hm⟩ := h _ hg
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl hs
    · exact .inr (List.mem_singleton.mp hm ▸ hs)
  have three : ∀ {s t u : Asks}, [s, t, u] ∈ groups → s ∈ S ∨ t ∈ S ∨ u ∈ S := fun hg => by
    obtain ⟨s', hs, hm⟩ := h _ hg
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl hs
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inr (.inl hs)
    · exact .inr (.inr (List.mem_singleton.mp hm ▸ hs))
  have after : ∃ t ∈ tails, ∀ u ∈ t, y :: u.map .fst ∈ S := by
    have use : ∀ u : List (Leaf Bits), [u] ∈ tails → y :: u.map .fst ∈ S → ∃ t ∈ tails, ∀ u ∈ t, y :: u.map .fst ∈ S :=
      fun u hu h => ⟨[u], hu, fun v hv => List.mem_singleton.mp hv ▸ h⟩
    rcases three (s := [y, a]) (t := [y, a, b]) (u := [y, b, a]) (by decide) with h₁ | h₁ | h₁
    · rcases three (s := [y, b]) (t := [y, a, b]) (u := [y, b, a]) (by decide) with h₂ | h₂ | h₂
      · refine ⟨[[f₁], [f₂]], by decide, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h₁
        · cases List.mem_singleton.mp hu
          exact h₂
      · exact use [f₁, f₂] (by decide) h₂
      · exact use [f₂, f₁] (by decide) h₂
    · exact use [f₁, f₂] (by decide) h₁
    · exact use [f₂, f₁] (by decide) h₁
  have both : ∃ turned, cond turned [b, a] [a, b] ∈ S ∧ cond turned [a, b, y] [b, a, y] ∈ S := by
    rcases two (s := [a, b]) (t := [b, a]) (by decide) with h₁ | h₁
    · rcases two (s := [b, a]) (t := [b, a, y]) (by decide) with h₂ | h₂
      · rcases two (s := [a, b, y]) (t := [b, a, y]) (by decide) with h₃ | h₃
        · exact ⟨true, h₂, h₃⟩
        · exact ⟨false, h₁, h₃⟩
      · exact ⟨false, h₁, h₂⟩
    · rcases two (s := [a, b]) (t := [a, b, y]) (by decide) with h₂ | h₂
      · rcases two (s := [a, b, y]) (t := [b, a, y]) (by decide) with h₃ | h₃
        · exact ⟨true, h₁, h₃⟩
        · exact ⟨false, h₂, h₃⟩
      · exact ⟨true, h₁, h₂⟩
  obtain ⟨turned, h₁, h₂⟩ := both
  obtain ⟨t, ht, h₃⟩ := after
  refine ⟨turned, t, ht, fun s hs => ?_⟩
  rcases List.mem_append.mp hs with hs | hs
  · revert hs
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact one (by decide)
    · exact one (by decide)
    · exact h₁
    · exact one (by decide)
    · exact one (by decide)
    · exact one (by decide)
    · exact one (by decide)
    · exact one (by decide)
    · exact h₂
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    exact h₃ u hu

/-! ## Needed -/

/-- **Only the tests of `g` tell the two programs apart.** -/
def OnlyBy (g : List Asks) (d d' : Tm [] Bits) (e e' : Piece) : Prop := ∀ s ∈ candidates, On d d' e e' s ↔ s ∉ g

/-- A check of `OnlyBy`, on the lists of at most `n` alternatives. -/
def onlyBy (n : Nat) (g : List Asks) (d d' : Tm [] Bits) (e e' : Piece) : Bool := candidates.all fun s =>
  if s ∈ g then REP27Env.fails n (pack d e) (pack d' e') s else REP27Env.passes n (pack d e) (pack d' e') s

theorem onlyBy_sound {n : Nat} {g : List Asks} {d d' : Tm [] Bits} {e e' : Piece} (h : onlyBy n g d d' e e' = true) :
    OnlyBy g d d' e e' := fun s hs => by
  have h := List.all_eq_true.mp h s hs
  by_cases hg : s ∈ g
  · rw [ite_eq_left hg] at h
    exact ⟨fun ho => (REP27Env.fails_sound h ho).elim, fun hn => (hn hg).elim⟩
  · rw [ite_eq_right hg] at h
    exact ⟨fun _ => hg, fun _ => REP27Env.passes_sound h⟩

/-- **`x₁` alone**: it's `true`, or `true` after the coin that `x₂` waits for. The piece asks for `x₂`. -/
theorem apart_a : OnlyBy [[a]] (.letS toss (.pair (.lit true) (waits c))) (.letS toss (.pair (waits c) (waits c)))
    (waits x₂) (waits x₂) := onlyBy_sound (n := 2) (by decide +kernel)
theorem apart_b : OnlyBy [[b]] (.letS toss (.pair (waits c) (.lit true))) (.letS toss (.pair (waits c) (waits c)))
    (waits x₁) (waits x₁) := onlyBy_sound (n := 2) (by decide +kernel)

/-- **Agreement in all marginals, not jointly**: each field waits for a coin, the same one or one of its own. The piece
makes up for it. So each bit alone, and every test with the piece, agrees. -/
theorem apart_joint : OnlyBy [[a, b], [b, a]] (.letS toss (.pair (waits c) (waits c))) (.pair (waits toss) (waits toss))
    (thenDo x₁ (waits toss)) (thenDo x₁ (waits x₂)) := onlyBy_sound (n := 3) (by decide +kernel)

/-! ### One order of the fields, and not the other -/

/-- Three coins, the last one first. -/
abbrev Three : Ctx := [.shared Bit, .shared Bit, .shared Bit]
abbrev c₀ : Tm Three Bit := .var (.there (.there .here))
abbrev c₁ : Tm Three Bit := .var (.there .here)
abbrev c₂ : Tm Three Bit := .var .here
def coins (u v : Tm Three Bit) : Tm [] Bits := .letS toss (.letS toss (.letS toss (.pair u v)))
/-- All three coins, in two orders. It shows the second of three, or the third of three. -/
def showsSecond : Tm Three Bit := thenDo c₀ (thenDo c₁ (thenDo c₂ c₁))
def showsThird : Tm Three Bit := thenDo c₁ (thenDo c₂ (thenDo c₀ c₂))

/-- **`x₂` and then `x₁`**, with or without the piece after them. If `x₂` is asked for first, its coin is out of the
way, and `x₁` shows the first or the second of the other two. -/
theorem apart_ba : OnlyBy [[b, a], [b, a, y]] (coins showsSecond (waits c₀)) (coins showsThird (waits c₀))
    (thenDo x₂ (thenDo toss x₁)) (thenDo x₂ (thenDo x₁ (thenDo toss x₁))) := onlyBy_sound (n := 4) (by decide +kernel)
theorem apart_ab : OnlyBy [[a, b], [a, b, y]] (coins (waits c₀) showsSecond) (coins (waits c₀) showsThird)
    (thenDo x₁ (thenDo toss x₂)) (thenDo x₁ (thenDo x₂ (thenDo toss x₂))) := onlyBy_sound (n := 4) (by decide +kernel)

/-! ### In a common environment, from step REP27 -/

theorem apart_y : OnlyBy [[y]] (oneCoin c c) (oneCoin c c) (thenDo x₁ (.lit false)) (.lit false) :=
  onlyBy_sound (n := 1) (by decide +kernel)

theorem apart_yb : OnlyBy [[y, b], [y, a, b], [y, b, a]] (oneCoin (waits c) c) (oneCoin (waits c) c)
    (thenDo x₁ (thenDo toss (.lit false))) (thenDo toss (thenDo x₁ (.lit false))) :=
  onlyBy_sound (n := 3) (by decide +kernel)
theorem apart_ya : OnlyBy [[y, a], [y, a, b], [y, b, a]] (oneCoin c (waits c)) (oneCoin c (waits c))
    (thenDo x₂ (thenDo toss (.lit false))) (thenDo toss (thenDo x₂ (.lit false))) :=
  onlyBy_sound (n := 3) (by decide +kernel)

theorem apart_ayb : OnlyBy [[a, y, b]] (.pair (waits toss) toss) (.pair (waits toss) toss)
    (thenDo x₁ (thenDo x₂ (thenDo toss (.lit false)))) (thenDo toss (thenDo x₂ (thenDo x₁ (.lit false)))) :=
  onlyBy_sound (n := 3) (by decide +kernel)
theorem apart_bya : OnlyBy [[b, y, a]] (.pair toss (waits toss)) (.pair toss (waits toss))
    (thenDo x₂ (thenDo x₁ (thenDo toss (.lit false)))) (thenDo toss (thenDo x₁ (thenDo x₂ (.lit false)))) :=
  onlyBy_sound (n := 3) (by decide +kernel)

def longSecond : Tm [] Bits := .letS toss (.pair (waits c) (thenDo toss (waits c)))
def longFirst : Tm [] Bits := .letS toss (.pair (thenDo toss (waits c)) (waits c))

theorem apart_ay : OnlyBy [[a, y]] longSecond longSecond
    (thenDo toss (.ite toss (thenDo x₁ (.lit false)) (thenDo x₂ (.lit false))))
    (thenDo x₁ (.ite toss (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))))) :=
  onlyBy_sound (n := 5) (by decide +kernel)
theorem apart_by : OnlyBy [[b, y]] longFirst longFirst
    (thenDo toss (.ite toss (thenDo x₂ (.lit false)) (thenDo x₁ (.lit false))))
    (thenDo x₂ (.ite toss (thenDo toss (.lit false)) (thenDo x₁ (thenDo toss (.lit false))))) :=
  onlyBy_sound (n := 5) (by decide +kernel)

theorem apart_aby : OnlyBy [[a, b, y], [b, a, y]] (.pair (waits toss) (waits toss)) (.pair (waits toss) (waits toss))
    (thenDo x₁ (.ite toss (thenDo toss (thenDo toss (resultThen x₂)))
      (thenDo toss (thenDo x₂ (resultThen toss)))))
    (thenDo toss (.ite toss (thenDo toss (thenDo x₁ (resultThen x₂)))
      (thenDo x₁ (thenDo x₂ (resultThen toss))))) :=
  onlyBy_sound (n := 6) (by decide +kernel)

/-- **For each group two programs that only its tests tell apart.** -/
theorem apart : ∀ g ∈ groups, ∃ d d' e e', OnlyBy g d d' e e' := by
  simp only [groups, List.forall_mem_cons]
  exact ⟨⟨_, _, _, _, apart_a⟩, ⟨_, _, _, _, apart_b⟩, ⟨_, _, _, _, apart_joint⟩, ⟨_, _, _, _, apart_ab⟩,
    ⟨_, _, _, _, apart_ba⟩, ⟨_, _, _, _, apart_y⟩, ⟨_, _, _, _, apart_ay⟩, ⟨_, _, _, _, apart_by⟩,
    ⟨_, _, _, _, apart_ayb⟩, ⟨_, _, _, _, apart_bya⟩, ⟨_, _, _, _, apart_aby⟩, ⟨_, _, _, _, apart_ya⟩,
    ⟨_, _, _, _, apart_yb⟩, fun _ h => (List.not_mem_nil h).elim⟩

/-! ## The answer -/

/-- **Which sets of the 15 tests decide**: exactly those that hit the 13 groups. -/
theorem which {S : List Asks} (hS : ∀ s ∈ S, s ∈ candidates) : Decides₂ S ↔ Hits S := by
  constructor
  · intro hd g hg
    refine Decidable.byContradiction fun hn => ?_
    obtain ⟨d, d', e, e', h⟩ := apart g hg
    have all := hd d d' e e' fun s hs => (h s (hS s hs)).mpr fun hm => hn ⟨s, hs, hm⟩
    have some : ∀ g ∈ groups, ∃ s ∈ candidates, s ∈ g ∧ s ≠ [] := by decide +kernel
    obtain ⟨s, hc, hm, hne⟩ := some g hg
    exact (h s hc).mp (on_all.mpr all s hne) hm
  · intro h d d' e e' ho
    obtain ⟨turned, t, ht, hs⟩ := hits_six h
    exact six_decide turned ht d d' e e' fun s hm => ho s (hs s hm)

/-- **The same by six sets**: a set decides exactly if it has all tests of one of them. -/
theorem minimal {S : List Asks} (hS : ∀ s ∈ S, s ∈ candidates) :
    Decides₂ S ↔ ∃ turned, ∃ t ∈ tails, ∀ s ∈ six turned t, s ∈ S :=
  ⟨fun h => hits_six ((which hS).mp h), fun ⟨turned, _, ht, hs⟩ d d' e e' ho =>
    six_decide turned ht d d' e e' fun s hm => ho s (hs s hm)⟩

/-- Four of the six have ten tests, and two have eleven. -/
theorem sizes : ∀ turned, ∀ t ∈ tails, (six turned t).Nodup ∧ (∀ s ∈ six turned t, s ∈ candidates) ∧
    (six turned t).length = 9 + t.length := by decide +kernel

/-- **Ten tests are enough, and no fewer decide.** -/
theorem least_ten : (Decides₂ (six false [[f₁, f₂]]) ∧ (six false [[f₁, f₂]]).length = 10) ∧
    ∀ S : List Asks, (∀ s ∈ S, s ∈ candidates) → Decides₂ S → 10 ≤ S.length := by
  refine ⟨⟨six_decide false (by decide), rfl⟩, fun S hS hd => ?_⟩
  obtain ⟨turned, t, ht, hs⟩ := (minimal hS).mp hd
  obtain ⟨hn, _, hl⟩ := sizes turned t ht
  have h := length_le_of_nodup hn hs
  have : ∀ t ∈ tails, 1 ≤ t.length := by decide
  exact Nat.le_trans (Nat.add_le_add_left (this t ht) 9) (hl ▸ h)

/-! ## Clients and controls -/

/-- **Two tosses.** The field `x₁` tosses once and the piece once, or the field twice and the piece asks for it. All
values are `true`, and `x₂` isn't used. The tests with both `x₁` and `y` miss it. -/
theorem two_tosses : OnlyBy [[a], [y], [a, b], [b, a], [b, y], [y, b]] (.pair (waits toss) (.lit true))
    (.pair (thenDo toss (waits toss)) (.lit true)) (waits toss) (waits x₁) := onlyBy_sound (n := 2) (by decide +kernel)

/-- **Clients that ignore one field aren't enough**: all tests without `x₂` agree here, and all that ask for `x₂` with
something else. A client that asks for `x₂` alone sees one toss, or none. -/
theorem ignoring : (∀ s ∈ candidates, b ∉ s → On (.letS toss (.pair (waits c) (.lit true)))
      (.letS toss (.pair (waits c) (waits c))) (waits x₁) (waits x₁) s) ∧
    ¬ Agree (.letS (.letS toss (.pair (waits c) (.lit true))) (tup f₂ []))
      (.letS (.letS toss (.pair (waits c) (waits c))) (tup f₂ [])) :=
  ⟨fun s hs hb => (apart_b s hs).mpr fun h => hb (List.mem_singleton.mp h ▸ List.mem_cons_self),
    fun h => (apart_b [b] (by decide)).mp (on_fields.mp h) List.mem_cons_self⟩

/-- **Asking in one order isn't asking in the other.** Every test but `(x₂, x₁)` and `(x₂, x₁, y)` agrees, also
`(x₁, x₂)`. A client that asks for `x₂` first sees the difference. -/
theorem swapped : On (coins showsSecond (waits c₀)) (coins showsThird (waits c₀)) (thenDo x₂ (thenDo toss x₁))
      (thenDo x₂ (thenDo x₁ (thenDo toss x₁))) [a, b] ∧
    ¬ Agree (.letS (coins showsSecond (waits c₀)) (tup f₂ [f₁])) (.letS (coins showsThird (waits c₀)) (tup f₂ [f₁])) :=
  ⟨(apart_ba [a, b] (by decide)).mpr (by decide),
    fun h => (apart_ba [b, a] (by decide)).mp (on_fields.mp h) (by decide)⟩

/-- A control: a test that's left out of the ten is missed. Without `x₁` alone nothing else tells `apart_a` apart. -/
example : ¬ Decides₂ ((six false [[f₁, f₂]]).erase [a]) := fun h =>
  have hc : ∀ s ∈ (six false [[f₁, f₂]]).erase [a], s ∈ candidates := by decide +kernel
  absurd (least_ten.2 _ hc h) (by decide)

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.Uses.order_from_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms order_from_result
/-- info: 'Cleap.Trace.Obs.Uses.fewer_envs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fewer_envs
/-- info: 'Cleap.Tests.REP70Two.which' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms which
/-- info: 'Cleap.Tests.REP70Two.least_ten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least_ten
/-- info: 'Cleap.Tests.REP70Two.ignoring' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ignoring

end Cleap.Tests.REP70Two
