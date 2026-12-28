import Cleap.Bridge.REP140Three
import Cleap.Tests.REP129Join

/-!
# Cleap.Tests.REP140Seven: 1,960 tails for seven fields, and what 6,400 orders need (step REP140)

doc/TASK-LEAN-AFTER-1258.md; results in doc/reports/REPORT-REP140.md. This module uses `Cleap.Bridge.REP140Three` as another
study would.

* **`least`**: seven fields need 1,960 tails (step REP129). `firm`: so of 1,960 none can be left out.
* `spares`: the three spare lists of each field fit together. This needs no premise.
* **`left`**, **`seven`**: if three lists give all spare lists, the table is a `Kind`.
* **`next_bound`**: if they always do, and no table for the fields `0` to `6` is a `Kind`, seven fields need 6,400 orders. This
  is an implication. Neither premise is proved here.
* Four fields, for each case of `Kind`: `apart`, `one`, `same`. In `same` two extra lists are the same.
* Controls. `loose`: with three copies of the empty tail there are three empty extra lists, and tails can be left out.
  `more_there`: an extra list that is a tail and not empty can be left out.
-/

namespace Cleap.Tests.REP140

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides least_by)
open Extra (clean spare)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Seven fields -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} {a b c : List α}

/-- **Seven fields need 1,960 tails**, whatever they are. -/
theorem least (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Passes ws (wanted xs) xs) : 1960 ≤ ws.length := by
  refine Nat.lt_of_le_of_ne (REP89Join.two_more hx h₇ all h) fun e => ?_
  have T := clean_twoMore h (e.symm.trans (by rw [h₇, REP62Six.low_seven]))
  exact (REP117Seven.exists_final hx h₇ all T).elim (REP129.no_final hx h₇) (REP129.no_final hx h₇)

/-- **Of 1,960 tails none can be left out.** So none is there twice. -/
theorem firm (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : More 3 ws xs) : Firm ws xs :=
  h.firm fun us p => by
    have := least hx h₇ all p
    rw [h₇, REP62Six.low_seven]
    exact this

/-- **What is left** of a table with 1,960 tails, if three lists give its spare lists. -/
theorem left (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : More 3 ws xs)
    (G : Glues (spare ws xs) xs [a, b, c]) : ∃ a' b' c', [a, b, c].Perm [a', b', c'] ∧ Kind ws xs a' b' c' :=
  kinds h (firm hx h₇ all h) G hx (by omega) fun _ hd ht => REP94.four hx h₇ all hd ht

end

/-- **1,960 tails for seven fields, whatever they are**, have three spare lists for each field once they are clean, and these
fit together. The clean tails are different, and none can be left out. -/
theorem spares {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1960) :
    let vs := ws.map (clean (digits 7))
    More 3 vs (digits 7) ∧ vs.Nodup ∧ Firm vs (digits 7) ∧ (∀ m, (spare vs (digits 7) m).length = 3) ∧
      ∀ i j, i ≠ j → ((spare vs (digits 7) i).map (without j)).Perm ((spare vs (digits 7) j).map (without i)) := by
  have hn : (digits 7).Nodup := List.nodup_finRange 7
  have h₇ : (digits 7).length = 7 := List.length_finRange
  have M := clean_more (k := 3) h (hl.trans (by rw [h₇, REP62Six.low_seven]))
  have F := firm hn h₇ List.mem_finRange M
  have S := spare_fit M hn (by rw [h₇]; decide)
  exact ⟨M, F.distinct M.passes, F, fun m => S.1 m (List.mem_finRange m),
    fun i j => S.2 i (List.mem_finRange i) j (List.mem_finRange j)⟩

/-- **The reduction for the fields `0` to `6`.** -/
theorem seven {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1960)
    (G : ∃ a b c, Glues (spare (ws.map (clean (digits 7))) (digits 7)) (digits 7) [a, b, c]) :
    ∃ a b c, Kind (ws.map (clean (digits 7))) (digits 7) a b c := by
  obtain ⟨_, _, _, G⟩ := G
  obtain ⟨a, b, c, _, K⟩ := left (List.nodup_finRange 7) List.length_finRange List.mem_finRange (spares h hl).1 G
  exact ⟨a, b, c, K⟩

/-! ## What 6,400 orders need -/

section
variable {c : Ty} {F : List (Order c)}

/-- What a table for `k` fields that are left would need, if there is no such table. -/
def bound (k : Nat) : Nat := if k = 7 then 1961 else low k

/-- **What the question comes down to.** `glue`: three lists always give the spare lists of a table with three tails too many.
`none`: no table is a `Kind`. Then seven fields need 6,400 orders. -/
theorem next_bound (h : (Leaf.all c).length = 7)
    (glue : ∀ (ws : List (List (Leaf c))) (xs : List (Leaf c)), xs.Nodup → xs.length = 7 → More 3 ws xs →
      ∃ p q r, Glues (spare ws xs) xs [p, q, r])
    (none : ∀ ws p q r, ¬ Kind ws (digits 7) p q r) (hd : Decides F) : 6400 ≤ F.length := by
  have := least_by (t := bound) (fun ws xs hx hp => ?_) hd
  · rwa [h, show total bound 7 = 6400 by decide +kernel] at this
  · unfold bound
    by_cases e : xs.length = 7
    · rw [ite_eq_left e]
      have all : ∀ x, x ∈ xs := fun x => Decidable.byContradiction fun no => by
        have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hx⟩) fun y _ => y.mem_all
        rw [List.length_cons, e, h] at this
        exact absurd this (by decide)
      refine Nat.lt_of_le_of_ne (least hx e all hp) fun e' => ?_
      have M := clean_more (k := 3) hp (e'.symm.trans (by rw [e, REP62Six.low_seven]))
      obtain ⟨_, _, _, G⟩ := glue _ xs hx e M
      obtain ⟨p, q, r, _, K⟩ := left hx e all M G
      -- Each field gets its place as a name.
      have lt (x : Leaf c) : Absent.pos x xs < 7 := by
        have := Absent.pos_list (s := 0) hx ▸ List.mem_map_of_mem (f := fun x => 0 + Absent.pos x xs) (all x)
        have := (List.mem_range'_1.mp this).2
        rwa [e, Nat.zero_add, Nat.zero_add] at this
      have K := K.map hx (f := fun x => (⟨Absent.pos x xs, lt x⟩ : Fin 7)) fun x hx y hy e =>
        Absent.pos_inj hx hy (congrArg Fin.val e)
      have e : xs.map (fun x => (⟨Absent.pos x xs, lt x⟩ : Fin 7)) = digits 7 := by
        refine List.map_inj_right (f := Fin.val) (fun _ _ => Fin.eq_of_val_eq) |>.mp ?_
        rw [List.map_map]
        have := Absent.pos_list (s := 0) hx
        rw [e] at this
        refine Eq.trans (List.map_congr_left fun x _ => (Nat.zero_add _).symm) (this.trans ?_)
        decide
      exact none _ _ _ _ (e ▸ K)
    · rw [ite_eq_right e]
      exact hp.length hx

end

/-! ## Four fields -/

/-- A number with the digits 1 to 4 as a tail. -/
def spell : Nat → Nat → List (Fin 4) → List (Fin 4)
  | 0, _, w => w
  | k + 1, n, w => if n = 0 then w else spell k (n / 10) (⟨(n % 10 - 1) % 4, Nat.mod_lt _ (by decide)⟩ :: w)

def table (l : List Nat) : List (List (Fin 4)) := l.map (spell 4 · [])

/-- Whether the same lists are in both, each as often. -/
def alike (p q : List (List (Fin 4))) : Bool := (p ++ q).all fun v => p.count v == q.count v

theorem alike_perm {p q : List (List (Fin 4))} (h : alike p q = true) : p.Perm q := Extra.perm_of_count fun v => by
  by_cases c : v ∈ p ++ q
  · exact eq_of_beq (List.all_eq_true.mp h v c)
  · rw [List.count_eq_zero.mpr fun h => c (List.mem_append_left _ h),
      List.count_eq_zero.mpr fun h => c (List.mem_append_right _ h)]

/-- What is counted: `rs` accounts for the surplus. -/
def counts (ws rs : List (List (Fin 4))) : Bool := ws.all (fun w => decide w.Nodup) &&
  (digits 4).all fun m => alike (ws.map (without m)) (rs.map (without m) ++ Extra.targets (digits 4) m)

theorem counts_iff {ws rs : List (List (Fin 4))} (h : counts ws rs = true) : Surplus ws (digits 4) rs :=
  have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  ⟨fun w hw => of_decide_eq_true (List.all_eq_true.mp h₁ w hw), fun _ _ x _ => List.mem_finRange x,
    fun m hm => alike_perm (List.all_eq_true.mp h₂ m hm)⟩

/-- No tail can be left out: each but the empty one is alone in giving some required list. -/
def firmly (ws : List (List (Fin 4))) : Bool := decide ws.Nodup &&
  ws.all fun v => v.isEmpty || (digits 4).any fun m => !((ws.erase v).map (without m)).contains (without m v)

theorem firmly_iff {ws rs : List (List (Fin 4))} (h : firmly ws = true) (S : Surplus ws (digits 4) rs) : Firm ws (digits 4) :=
  fun v hv p => by
    obtain ⟨hd, a⟩ := Bool.and_eq_true_iff.mp h
    have hd := of_decide_eq_true hd
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp a v hv) with e | e
    · cases List.isEmpty_iff.mp e
      exact ((List.nodup_cons.mp ((Extra.take_out hv).nodup_iff.mp hd)).1) p.1
    · obtain ⟨m, hm, no⟩ := List.any_eq_true.mp e
      have := p.onto (List.nodup_finRange 4) hm (without m v) (Extra.mem_targets.mpr
        ⟨(S.nodup v hv).sublist List.filter_sublist, fun x hx => ⟨List.mem_finRange x, (mem_without.mp hx).2⟩⟩)
      rw [List.contains_iff_mem.mpr this] at no
      cases no

/-- A table for four fields of one kind, and none of its tails can be left out. -/
def Shown (ws : List (List (Fin 4))) (a b c : List (Fin 4)) : Prop := Kind ws (digits 4) a b c ∧ Firm ws (digits 4)

theorem shown {ws : List (List (Fin 4))} {a b c : List (Fin 4)} (h : counts ws [a, b, c] = true) (hf : firmly ws = true)
    (ho : [] ∈ ws) (hn : a.Nodup ∧ b.Nodup ∧ c.Nodup) (ab : a ∉ ws ∧ b ∉ ws) (p : Present ws a b c) : Shown ws a b c := by
  have S := counts_iff h
  have over (w : List (Fin 4)) : ∀ x ∈ w, x ∈ digits 4 := fun x _ => List.mem_finRange x
  refine ⟨⟨S, ho, of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1, ⟨hn.1, over a⟩, ⟨hn.2.1, over b⟩, ⟨hn.2.2, over c⟩, ab, ?_, p⟩,
    firmly_iff hf S⟩
  exact length_le_of_nodup (xs := digits 4) (hn.1.sublist List.filter_sublist) fun x _ => List.mem_finRange x

/- `scripts/rep140/tables.py` finds such tables. Nothing here depends on that. -/

def apartTable : List (List (Fin 4)) :=
  table [0, 14, 21, 23, 31, 34, 42, 124, 132, 241, 243, 413, 432, 1423, 2134, 3214, 3421, 4231, 4312]

/-- **All three are absent**, with three fields, four and three. -/
theorem apart : Shown apartTable [1, 0, 3] [3, 2, 1, 0] [3, 1, 2] :=
  shown (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (.all (by decide +kernel) (by decide) (by decide) (by decide))

def oneTable : List (List (Fin 4)) :=
  table [0, 1, 2, 3, 4, 21, 124, 132, 134, 231, 234, 312, 412, 431, 432, 1423, 2413, 3214, 3421]

/-- **One is the empty tail**, and the others are absent. One of these has only two fields, which `all` doesn't allow. -/
theorem one : Shown oneTable [0, 1] [2, 1, 0] [] :=
  shown (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (.one rfl (by decide) (by decide))

def sameTable : List (List (Fin 4)) :=
  table [0, 1, 2, 3, 4, 123, 124, 134, 234, 321, 421, 431, 432, 1243, 1324, 2134, 2341, 3142, 4123]

/-- **Two extra lists can be the same**, and the third is the empty tail. -/
theorem same : Shown sameTable [0, 1, 2, 3] [0, 1, 2, 3] [] :=
  shown (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (.one rfl (by decide) (by decide))

/-! ## Controls -/

/-- The table for four fields of step REP61, with three more copies of the empty tail. -/
def looseTable : List (List (Fin 4)) := [] :: [] :: [] :: REP61Six.four

/-- **Three empty extra lists**: as many tails, and the condition is met. But tails can be left out, and this is no `Kind`. So
that none can be left out is needed for the classification. -/
theorem loose : counts looseTable [[], [], []] = true ∧ looseTable.length = low 4 + 3 ∧ firmly looseTable = false ∧
    ∀ a b c, ¬ Kind looseTable (digits 4) a b c :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ _ K => absurd K.distinct (by decide +kernel)⟩

/-- **An extra list that is a tail and isn't empty**: the tail can be left out, as `Firm.present` says. -/
theorem more_there : counts ([3, 0, 1] :: [2, 0, 1] :: [2, 1, 0] :: REP61Six.four) [[3, 0, 1], [2, 0, 1], [2, 1, 0]] = true ∧
    firmly ([3, 0, 1] :: [2, 0, 1] :: [2, 1, 0] :: REP61Six.four) = false := by decide +kernel

/-- **Other lists are refused**: `apartTable` has no other surplus of this form with one list turned round. -/
theorem wrong_list : counts apartTable [[1, 0, 3], [0, 1, 2, 3], [3, 1, 2]] = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP140.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least
/-- info: 'Cleap.Tests.REP140.firm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms firm
/-- info: 'Cleap.Tests.REP140.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms left
/-- info: 'Cleap.Tests.REP140.spares' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spares
/-- info: 'Cleap.Tests.REP140.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven
/-- info: 'Cleap.Tests.REP140.next_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms next_bound
/-- info: 'Cleap.Tests.REP140.alike_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alike_perm
/-- info: 'Cleap.Tests.REP140.counts_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counts_iff
/-- info: 'Cleap.Tests.REP140.firmly_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms firmly_iff
/-- info: 'Cleap.Tests.REP140.shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shown
/-- info: 'Cleap.Tests.REP140.apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms apart
/-- info: 'Cleap.Tests.REP140.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one
/-- info: 'Cleap.Tests.REP140.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same
/-- info: 'Cleap.Tests.REP140.loose' depends on axioms: [propext] -/
#guard_msgs in #print axioms loose
/-- info: 'Cleap.Tests.REP140.more_there' depends on axioms: [propext] -/
#guard_msgs in #print axioms more_there
/-- info: 'Cleap.Tests.REP140.wrong_list' depends on axioms: [propext] -/
#guard_msgs in #print axioms wrong_list

end Cleap.Tests.REP140
