import Cleap.Bridge.REP126Parts

/-!
# Cleap.Bridge.REP131Steps: parts that use each other's words (step REP131)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP131.md. By step REP126 a table for `n + 1` fields is impossible
if one part must have a word that another can't have. Here a word that is known from one part helps in the next, for as many
steps as needed. So a claim about a part can be weaker, with more words that the table is known to have or not to have, and
its certificate is much shorter.

* **`Step`**: a part without a field `z`, and a word that this part must have, or can't have. **`leads`**: each step follows
  from a claim and the words of the steps before it, and at last one part is impossible. **`leads_sound`**: then the table is.
* **`Named.alone`**: of two absent lists the part without a field that only `p` has lacks only `q`. `opened` undoes `close`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Parts

open Absent (Word same same_iff)

/-- In the part without `z`, `word` is there or it isn't. The word has the names of the table. -/
structure Step where
  z : Nat
  word : Word
  there : Bool

/-- That no part without `z` of a table that lacks `gone` has the words `known` and none of `no`. All have the names of the
table, and the words with `z` don't count. -/
def within_part (n z : Nat) (gone known no : List Word) : Claim :=
  { gone := rest n z gone, known := rest n z known, no := rest n z no }

/-- Whether the steps follow from the claims `T`, each with the words before it, and then the part without `last` is
impossible. -/
def leads (n : Nat) (T : List Claim) (gone : List Word) (last : Nat) : List Step → List Word → List Word → Bool
  | [], known, no => Nat.ble last n && follows n T (within_part n last gone known no)
  | s :: ss, known, no => (Nat.ble s.z n && !s.word.any (Nat.beq s.z)) &&
      bif s.there then follows n T (within_part n s.z gone known (s.word :: no)) && leads n T gone last ss (s.word :: known) no
      else follows n T (within_part n s.z gone (s.word :: known) no) && leads n T gone last ss known (s.word :: no)

section
variable {n : Nat} {T : List Claim} (hT : ∀ d ∈ T, d.Holds n) {gone ws : List Word} (N : Named (n + 1) ws gone)
  (o : ∀ g ∈ gone, ∀ x ∈ g, x ≤ n)
include hT N o

theorem part_impossible {z : Nat} (hz : z ≤ n) {known no : List Word} (K : ∀ v ∈ known, v ∈ ws) (O : ∀ v ∈ no, v ∉ ws)
    (h : follows n T (within_part n z gone known no) = true) : False := by
  have back {l : List Word} {v : Word} (hv : v ∈ rest n z l) : ∃ w ∈ l, z ∉ w ∧ w.map (close n z) = v := by
    obtain ⟨w, hw, e⟩ := List.mem_map.mp hv
    obtain ⟨hw, a⟩ := List.mem_filter.mp hw
    exact ⟨w, hw, avoids.mp a, e⟩
  refine follows_sound hT h _ _ (.inr rfl) (N.part o hz) (fun v hv => ?_) fun v hv h' => ?_
  · obtain ⟨w, hw, a, rfl⟩ := back hv
    exact (mem_rest hz a).mpr (K w hw)
  · obtain ⟨w, hw, a, rfl⟩ := back hv
    exact O w hw ((mem_rest hz a).mp h')

/-- **Steps that follow from claims that hold refute the table.** -/
theorem leads_sound {last : Nat} : ∀ {ss : List Step} {known no : List Word}, (∀ v ∈ known, v ∈ ws) → (∀ v ∈ no, v ∉ ws) →
    leads n T gone last ss known no = true → False
  | [], _, _, K, O, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact part_impossible hT N o (Nat.le_of_ble_eq_true h₁) K O h₂
  | s :: ss, known, no, K, O, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    have hz := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h₁).1
    cases e : s.there with
    | true =>
      rw [e] at h₂
      obtain ⟨h₂, h₃⟩ := Bool.and_eq_true_iff.mp h₂
      refine leads_sound (List.forall_mem_cons.mpr ⟨Decidable.byContradiction fun c => ?_, K⟩) O h₃
      exact part_impossible hT N o hz K (List.forall_mem_cons.mpr ⟨c, O⟩) h₂
    | false =>
      rw [e] at h₂
      obtain ⟨h₂, h₃⟩ := Bool.and_eq_true_iff.mp h₂
      refine leads_sound K (List.forall_mem_cons.mpr ⟨fun c => ?_, O⟩) h₃
      exact part_impossible hT N o hz (List.forall_mem_cons.mpr ⟨c, K⟩) O h₂

end

/-- Some steps, and the part that is impossible after them. -/
structure Way where
  steps : List Step
  last : Nat

/-- Whether a way refutes the tables that lack `gone`. -/
def Way.refutes (n : Nat) (T : List Claim) (gone : List Word) (w : Way) : Bool :=
  gone.all (·.all (Nat.ble · n)) && leads n T gone w.last w.steps [] []

/-- **A way whose claims hold refutes each table.** -/
theorem Way.sound {n : Nat} {T : List Claim} (hT : ∀ d ∈ T, d.Holds n) {gone : List Word} {w : Way}
    (h : w.refutes n T gone = true) (ws : List Word) : ¬ Named (n + 1) ws gone := fun N => by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact leads_sound hT N (fun g hg x hx => Nat.le_of_ble_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h₁ g hg) x hx))
    (List.forall_mem_nil _) (List.forall_mem_nil _) h₂

/-! ## A part that lacks one of two lists -/

/-- **Without a field that only `p` has, `q` is the only absent list.** -/
theorem Named.alone {n : Nat} {ws : List Word} {p q : Word} (N : Named (n + 1) ws [p, q]) (hp : ∀ x ∈ p, x < n + 1)
    (hq : q.Nodup ∧ ∀ x ∈ q, x < n + 1) {z : Nat} (hz : z ∈ p) (no : z ∉ q) :
    (∃ vs, Named n vs [named n z q]) ∧ (named n z q).Nodup ∧ ∀ x ∈ named n z q, x ∈ List.range n := by
  have le := Nat.lt_succ_iff.mp (hp z hz)
  have P := N.part (fun g hg x hx => Nat.lt_succ_iff.mp (by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hp x hx
    · exact hq.2 x (List.mem_singleton.mp hg ▸ hx))) le
  have e : Parts.rest n z [p, q] = [named n z q] := by
    unfold Parts.rest
    rw [List.filter_cons, ite_eq_right fun h => avoids.mp h hz, List.filter_cons, ite_eq_left (avoids.mpr no)]
    rfl
  refine ⟨⟨_, e ▸ P⟩, nodup_map hq.1 fun x _ y _ => close_inj le x y, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact List.mem_range.mpr (close_lt (Nat.lt_succ_iff.mp (hq.2 y hy)) (fun e => no (e ▸ hy)) le)

/-- The names of a part, back in the table: there is a place for `z` again. -/
def opened (z : Nat) (v : Word) : Word := v.map fun x => bif Nat.blt x z then x else x + 1

theorem opened_named {n z : Nat} {v : Word} (hv : ∀ x ∈ v, x ≤ n) (no : z ∉ v) : opened z (named n z v) = v := by
  unfold opened named
  rw [List.map_map]
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id v)
  have a := hv x hx
  have b : x ≠ z := fun e => no (e ▸ hx)
  show (bif Nat.blt (close n z x) z then close n z x else close n z x + 1) = x
  rw [Bool.cond_eq_ite]
  simp only [Nat.blt_eq]
  unfold close
  repeat' split
  all_goals omega

end Cleap.Trace.Obs.FieldsEnv.Parts
