import Cleap.Bridge.REP121Near
import Cleap.Bridge.REP126Parts
import Cleap.Bridge.REP152Faces
import Cleap.Bridge.REP175Lists

/-!
# Cleap.Bridge.REP202Line: the order of the fields if an absent list has just three of them (step REP202)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP202"; results in doc/reports/REPORT-REP202.md. In a table, one of `[x, y]` and `[y, x]` is there
for each two fields. If each absent list has four fields or more, these pairs put the fields in one line (`Surplus.line`, step REP118),
and the other steps name the fields along it.

* **`line_or_ring`**: if just one absent list `s` has three fields, and the others have more, the fields stand in one line, or the
  fields of `s` form a ring, `x` before `y` before `z` before `x`. In a ring each other field is before all three, or after all three.
* **`places`**: so the fields have the names 0 to 6 along a line, where the ring, if there is one, has three names in a row.
* `before`: which of two names comes first. `order`: the names without one of them, in the order in which the pairs run.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Ring

open Rest
open Absent (Word pos)

/-- Which of two names comes first: along the line, or with a ring at `k`, `k + 1` and `k + 2`. -/
def before : Option Nat → Nat → Nat → Bool
  | none, i, j => Nat.blt i j
  | some k, i, j => bif Nat.beq i k && Nat.beq j (k + 2) then false else Nat.blt i j || (Nat.beq i (k + 2) && Nat.beq j k)

/-- The names without `a`. Without the middle one of the ring, its last one comes before its first. -/
def order : Option Nat → Nat → Word
  | none, a => (List.range 7).filter fun x => !Nat.beq x a
  | some k, a => bif Nat.beq a (k + 1) then List.range k ++ (k + 2) :: k :: (List.range 7).filter (Nat.blt (k + 2))
    else (List.range 7).filter fun x => !Nat.beq x a

/-- The faces whose pairs run along `order`: with a ring, those without one of its fields. -/
def cuts : Option Nat → Nat → Bool
  | none, _ => true
  | some k, a => Nat.ble k a && Nat.ble a (k + 2)

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs s : List α}

/-- `x`, `y` and `z` are the fields of `s`, each comes before the next, and all others are before them or after them. -/
structure Around (ws : List (List α)) (xs s : List α) (x y z : α) : Prop where
  fields : s.Perm [x, y, z]
  xy : [x, y] ∈ ws
  yz : [y, z] ∈ ws
  zx : [z, x] ∈ ws
  rest : ∀ d ∈ xs, d ∉ s → ([d, x] ∈ ws ∧ [d, y] ∈ ws ∧ [d, z] ∈ ws) ∨ ([x, d] ∈ ws ∧ [y, d] ∈ ws ∧ [z, d] ∈ ws)
  line : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ¬ (a ∈ s ∧ b ∈ s ∧ c ∈ s) → [a, b] ∈ ws → [b, c] ∈ ws → [a, c] ∈ ws

theorem one_of_two (S : Rest.Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws) (three : ∀ r ∈ rs, r.Nodup ∧ 3 ≤ r.length) :
    ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ([x, y] ∈ ws ∨ [y, x] ∈ ws) ∧ ¬ ([x, y] ∈ ws ∧ [y, x] ∈ ws) := fun x hx y hy ne => by
  have a : x ∈ [x, y] := .head _
  have b : y ∈ [x, y] := .tail _ (.head _)
  have := (few_tight S hn ho (ts := [x, y])
    (List.nodup_cons.mpr ⟨fun h => ne (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩)
    (fun v hv => (List.mem_cons.mp hv).elim (· ▸ hx) fun h => List.mem_singleton.mp h ▸ hy) (Nat.le_refl 2) three).one_way a b ne
  rwa [two_mem a b, two_mem b a] at this

omit [DecidableEq α] in
theorem three_nodup {x y z : α} (n₁ : x ≠ y) (n₂ : x ≠ z) (n₃ : y ≠ z) : [x, y, z].Nodup :=
  List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim n₁ fun h => n₂ (List.mem_singleton.mp h),
    List.nodup_cons.mpr ⟨fun h => n₃ (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩⟩

/-- **The fields stand in one line, or those of the short list form a ring.** -/
theorem line_or_ring (S : Rest.Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws) (three : ∀ r ∈ rs, r.Nodup ∧ 3 ≤ r.length)
    (short : ∀ r ∈ rs, r.length = 3 → r = s) : Line ws xs ∨ ∃ x y z, Around ws xs s x y z := by
  have one := one_of_two S hn ho three
  -- three fields in a row stand in one line, or are those of `s`
  have tri : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, [a, b] ∈ ws → [b, c] ∈ ws → [a, c] ∈ ws ∨ (s ∈ rs ∧ a ≠ c ∧ s.Perm [a, b, c]) := by
    intro a ha b hb c hc h₁ h₂
    have n₁ := S.pair_ne h₁
    have n₃ := S.pair_ne h₂
    have n₂ : a ≠ c := by rintro rfl; exact (one a ha b hb n₁).2 ⟨h₁, h₂⟩
    have sub : ∀ v ∈ [a, b, c], v ∈ xs := fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ha
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hb
      · exact List.mem_singleton.mp hv ▸ hc
    have nd := three_nodup n₁ n₂ n₃
    by_cases h : ∃ r ∈ rs, ∀ x ∈ r, x ∈ [a, b, c]
    · obtain ⟨r, hr, o⟩ := h
      have l : r.length = 3 := Nat.le_antisymm (length_le_of_nodup (three r hr).1 o) (three r hr).2
      have e := short r hr l
      obtain ⟨t, p⟩ := Extra.cover_perm (three r hr).1 o
      have t₀ : t = [] := List.length_eq_zero_iff.mp (by have := p.length_eq; rw [List.length_append, l] at this; exact Nat.add_left_cancel (k := 0) this.symm)
      rw [t₀, List.append_nil] at p
      exact .inr ⟨e ▸ hr, n₂, e ▸ p.symm⟩
    · have T := (keep_tight S hn ho nd sub (by decide : 2 ≤ 3)).mpr fun r hr o => h ⟨r, hr, o⟩
      have a' : a ∈ [a, b, c] := .head _
      have b' : b ∈ [a, b, c] := .tail _ (.head _)
      have c' : c ∈ [a, b, c] := .tail _ (.tail _ (.head _))
      exact .inl ((two_mem a' c').mp (T.trans ((two_mem a' b').mpr h₁) ((two_mem b' c').mpr h₂)))
  by_cases L : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, [x, y] ∈ ws → [y, z] ∈ ws → [x, z] ∈ ws
  · exact .inl ⟨one, L⟩
  refine .inr ?_
  obtain ⟨x, hx, y, hy, z, hz, h₁, h₂, h₃⟩ : ∃ x ∈ xs, ∃ y ∈ xs, ∃ z ∈ xs, [x, y] ∈ ws ∧ [y, z] ∈ ws ∧ [x, z] ∉ ws :=
    Decidable.byContradiction fun no => L fun x hx y hy z hz h₁ h₂ =>
      Decidable.byContradiction fun h₃ => no ⟨x, hx, y, hy, z, hz, h₁, h₂, h₃⟩
  obtain ⟨hs, n, p⟩ := (tri x hx y hy z hz h₁ h₂).resolve_left h₃
  have h₃ := (one x hx z hz n).1.resolve_left h₃
  have line : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ¬ (a ∈ s ∧ b ∈ s ∧ c ∈ s) → [a, b] ∈ ws → [b, c] ∈ ws → [a, c] ∈ ws :=
    fun a ha b hb c hc no h h' => (tri a ha b hb c hc h h').resolve_right fun ⟨_, _, q⟩ =>
      no ⟨q.mem_iff.mpr (.head _), q.mem_iff.mpr (.tail _ (.head _)), q.mem_iff.mpr (.tail _ (.tail _ (.head _)))⟩
  have mx : x ∈ s := p.mem_iff.mpr (.head _)
  have my : y ∈ s := p.mem_iff.mpr (.tail _ (.head _))
  have mz : z ∈ s := p.mem_iff.mpr (.tail _ (.tail _ (.head _)))
  refine ⟨x, y, z, p, h₁, h₂, h₃, fun d hd no => ?_, line⟩
  have all {a : α} (ha : a ∈ s) (ha' : a ∈ xs) := one d hd a ha' fun e => no (e ▸ ha)
  rcases (all mx hx).1 with h | h
  · have hy' := line d hd x hx y hy (fun c => no c.1) h h₁
    exact .inl ⟨h, hy', line d hd y hy z hz (fun c => no c.1) hy' h₂⟩
  · refine .inr ⟨h, ?_⟩
    have hz' := line z hz x hx d hd (fun c => no c.2.2) h₃ h
    exact ⟨line y hy z hz d hd (fun c => no c.2.2) h₂ hz', hz'⟩

/-- **The fields have names along a line**, in which a ring has three names in a row. `ys` lists them. -/
theorem places (S : Rest.Surplus ws xs rs) (hn : xs.Nodup) (h₇ : xs.length = 7) (ho : [] ∈ ws) (three : ∀ r ∈ rs, r.Nodup ∧ 3 ≤ r.length)
    (short : ∀ r ∈ rs, r.length = 3 → r = s) : ∃ ys : List α, ys.Perm xs ∧ ∃ o : Option Nat,
      (∀ x ∈ xs, ∀ y ∈ xs, before o (pos x ys) (pos y ys) = true → [x, y] ∈ ws) ∧
      ∀ k, o = some k → k < 5 ∧ ∀ x ∈ xs, x ∈ s ↔ k ≤ pos x ys ∧ pos x ys ≤ k + 2 := by
  have one := one_of_two S hn ho three
  rcases line_or_ring S hn ho three short with L | ⟨x, y, z, A⟩
  · have p := arrange_perm ws xs
    refine ⟨_, p, none, fun x hx y hy h => ?_, nofun⟩
    exact Single.runs_pos (L.runs hn fun _ h => h) (p.mem_iff.mpr hx) (p.mem_iff.mpr hy) (Nat.blt_eq.mp h)
  -- turn the pair of the last and the first field round: then all stand in one line
  have mx : x ∈ s := A.fields.mem_iff.mpr (.head _)
  have my : y ∈ s := A.fields.mem_iff.mpr (.tail _ (.head _))
  have mz : z ∈ s := A.fields.mem_iff.mpr (.tail _ (.tail _ (.head _)))
  have only {a : α} (h : a ∈ s) : a = x ∨ a = y ∨ a = z := by
    rcases List.mem_cons.mp (A.fields.mem_iff.mp h) with h | h
    · exact .inl h
    · exact .inr ((List.mem_cons.mp h).imp_right List.mem_singleton.mp)
  have hx := S.over _ A.xy x (.head _)
  have hy := S.over _ A.yz y (.head _)
  have hz := S.over _ A.zx z (.head _)
  have xy := S.pair_ne A.xy
  have yz := S.pair_ne A.yz
  have zx := S.pair_ne A.zx
  let vs := [x, z] :: ws.filter fun w => !decide (w = [z, x])
  have mem {a b : α} : [a, b] ∈ vs ↔ (a = x ∧ b = z) ∨ ([a, b] ∈ ws ∧ ¬ (a = z ∧ b = x)) := by
    show [a, b] ∈ _ :: _ ↔ _
    rw [List.mem_cons, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [List.cons.injEq, and_true]
  have xz : [x, z] ∉ ws := fun h => (one x hx z hz zx.symm).2 ⟨h, A.zx⟩
  have L : Line vs xs := by
    refine ⟨fun a ha b hb ne => ?_, fun a ha b hb c hc h₁ h₂ => ?_⟩
    · rw [mem, mem]
      have o := one a ha b hb ne
      by_cases e : a = x ∧ b = z
      · obtain ⟨rfl, rfl⟩ := e
        exact ⟨.inl (.inl ⟨rfl, rfl⟩), fun h => h.2.elim (fun h => zx h.1) fun h => h.2 ⟨rfl, rfl⟩⟩
      by_cases e' : a = z ∧ b = x
      · obtain ⟨rfl, rfl⟩ := e'
        exact ⟨.inr (.inl ⟨rfl, rfl⟩), fun h => h.1.elim (fun h => zx h.1) fun h => h.2 ⟨rfl, rfl⟩⟩
      · refine ⟨o.1.imp (fun h => .inr ⟨h, e'⟩) fun h => .inr ⟨h, fun c => e ⟨c.2, c.1⟩⟩, fun h => o.2 ⟨?_, ?_⟩⟩
        · exact (h.1.resolve_left e).1
        · exact (h.2.resolve_left fun c => e' ⟨c.2, c.1⟩).1
    · rw [mem] at h₁ h₂ ⊢
      by_cases i : a ∈ s ∧ b ∈ s ∧ c ∈ s
      · obtain ⟨i₁, i₂, i₃⟩ := i
        have yx : [y, x] ∉ ws := fun h => (one x hx y hy xy).2 ⟨A.xy, h⟩
        have zy : [z, y] ∉ ws := fun h => (one y hy z hz yz).2 ⟨A.yz, h⟩
        have no (d : α) : [d, d] ∉ ws := fun h => S.pair_ne h rfl
        have key {a b : α} (ha : a ∈ s) (hb : b ∈ s) (h : (a = x ∧ b = z) ∨ ([a, b] ∈ ws ∧ ¬ (a = z ∧ b = x))) :
            (a = x ∧ b = y) ∨ (a = y ∧ b = z) ∨ (a = x ∧ b = z) := by
          rcases h with h | h
          · exact .inr (.inr h)
          rcases only ha with rfl | rfl | rfl <;> rcases only hb with rfl | rfl | rfl <;>
            first
            | exact .inl ⟨rfl, rfl⟩
            | exact .inr (.inl ⟨rfl, rfl⟩)
            | exact .inr (.inr ⟨rfl, rfl⟩)
            | exact absurd h.1 (no _)
            | exact absurd h.1 yx
            | exact absurd h.1 zy
            | exact (h.2 ⟨rfl, rfl⟩).elim
        rcases key i₁ i₂ h₁ with p | p | p <;> rcases key i₂ i₃ h₂ with q | q | q <;>
          first
          | exact .inl ⟨p.1, q.2⟩
          | exact absurd (p.2.symm.trans q.1) xy.symm
          | exact absurd (p.2.symm.trans q.1) yz.symm
          | exact absurd (p.2.symm.trans q.1) zx
      have i' : ¬ (a = x ∧ c = z) → ¬ (a = z ∧ c = x) → [a, c] ∈ ws → (a = x ∧ c = z) ∨ ([a, c] ∈ ws ∧ ¬ (a = z ∧ c = x)) :=
        fun _ h h' => .inr ⟨h', h⟩
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨h₁, n₁⟩
      · -- `x` before `z` before `c`
        have nc : c ∉ s := fun h => i ⟨mx, mz, h⟩
        have h₂ := (h₂.resolve_left fun h => zx h.1).1
        have := (A.rest c hc nc).resolve_left fun h => (one _ hz c hc fun e => nc (e ▸ mz)).2 ⟨h₂, h.2.2⟩
        exact .inr ⟨this.1, fun h => zx h.1.symm⟩
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨h₂, n₂⟩
      · have na : a ∉ s := fun h => i ⟨h, mx, mz⟩
        have := (A.rest a ha na).resolve_right fun h => (one a ha _ hx fun e => na (e ▸ mx)).2 ⟨h₁, h.1⟩
        exact .inr ⟨this.2.2, fun h => zx h.2⟩
      · refine .inr ⟨A.line a ha b hb c hc i h₁ h₂, ?_⟩
        rintro ⟨rfl, rfl⟩
        have nb : b ∉ s := fun h => i ⟨mz, h, mx⟩
        rcases A.rest b hb nb with h | h
        · exact (one _ hz b hb fun e => nb (e ▸ mz)).2 ⟨h₁, h.2.2⟩
        · exact (one _ hx b hb fun e => nb (e ▸ mx)).2 ⟨h.1, h₂⟩
  have p := arrange_perm vs xs
  have R := L.runs hn fun _ h => h
  generalize arrange vs xs = ys at p R
  have run {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (h : pos a ys < pos b ys) : [a, b] ∈ vs :=
    Single.runs_pos R (p.mem_iff.mpr ha) (p.mem_iff.mpr hb) h
  have less {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) (h : [a, b] ∈ vs) : pos a ys < pos b ys := by
    rcases Nat.lt_trichotomy (pos a ys) (pos b ys) with l | e | l
    · exact l
    · exact (ne (Absent.pos_inj (p.mem_iff.mpr ha) (p.mem_iff.mpr hb) e)).elim
    · exact ((L.one a ha b hb ne).2 ⟨h, run hb ha l⟩).elim
  have l₁ := less hx hy xy (mem.mpr (.inr ⟨A.xy, fun h => zx h.1.symm⟩))
  have l₂ := less hy hz yz (mem.mpr (.inr ⟨A.yz, fun h => zx h.2⟩))
  have top {a : α} (ha : a ∈ xs) : pos a ys < 7 := h₇ ▸ p.length_eq ▸ Single.pos_lt (p.mem_iff.mpr ha)
  -- no other field is between them
  have between : ∀ d ∈ xs, pos x ys < pos d ys → pos d ys < pos z ys → d = y := fun d hd h₁ h₂ => by
    by_cases m : d ∈ s
    · rcases only m with rfl | rfl | rfl
      · exact (Nat.lt_irrefl _ h₁).elim
      · rfl
      · exact (Nat.lt_irrefl _ h₂).elim
    have g₁ := (mem.mp (run hx hd h₁)).resolve_left fun h => m (h.2 ▸ mz)
    have g₂ := (mem.mp (run hd hz h₂)).resolve_left fun h => m (h.1 ▸ mx)
    rcases A.rest d hd m with h | h
    · exact ((one x hx d hd fun e => m (e ▸ mx)).2 ⟨g₁.1, h.1⟩).elim
    · exact ((one d hd z hz fun e => m (e ▸ mz)).2 ⟨g₂.1, h.2.2⟩).elim
  have at_ : ∀ i < 7, ∃ d ∈ xs, pos d ys = i := fun i hi => by
    have e := Absent.pos_list (s := 0) (p.nodup_iff.mpr hn)
    have : i ∈ ys.map fun x => 0 + pos x ys := by
      rw [e, p.length_eq, h₇]; exact List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
    obtain ⟨d, hd, e⟩ := List.mem_map.mp this
    exact ⟨d, p.mem_iff.mp hd, by omega⟩
  have tz := top hz
  have e₁ : pos y ys = pos x ys + 1 := by
    obtain ⟨d, hd, e⟩ := at_ (pos x ys + 1) (by omega)
    exact between d hd (by omega) (by omega) ▸ e
  have e₂ : pos z ys = pos x ys + 2 := by
    obtain ⟨d, hd, e⟩ := at_ (pos x ys + 2) (by omega)
    by_cases l : pos x ys + 2 < pos z ys
    · have := between d hd (by omega) (by omega); rw [this] at e; omega
    · omega
  refine ⟨ys, p, some (pos x ys), fun a ha b hb h => ?_, fun k hk => ?_⟩
  · have name {c d : α} (hc : c ∈ xs) (hd : d ∈ xs) (e : pos c ys = pos d ys) : c = d :=
      Absent.pos_inj (p.mem_iff.mpr hc) (p.mem_iff.mpr hd) e
    have h : (bif Nat.beq (pos a ys) (pos x ys) && Nat.beq (pos b ys) (pos x ys + 2) then false else
      Nat.blt (pos a ys) (pos b ys) || (Nat.beq (pos a ys) (pos x ys + 2) && Nat.beq (pos b ys) (pos x ys))) = true := h
    cases c : (Nat.beq (pos a ys) (pos x ys) && Nat.beq (pos b ys) (pos x ys + 2)) with
    | true => rw [c] at h; cases h
    | false =>
      rw [c] at h
      have h : (Nat.blt (pos a ys) (pos b ys) || (Nat.beq (pos a ys) (pos x ys + 2) && Nat.beq (pos b ys) (pos x ys))) = true := h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · refine ((mem.mp (run ha hb (Nat.blt_eq.mp h))).resolve_left fun e => ?_).1
        rw [e.1, e.2, e₂, Nat.beq_refl, Nat.beq_refl] at c; cases c
      · obtain ⟨g₁, g₂⟩ := Bool.and_eq_true_iff.mp h
        have g₁ := name ha hz (e₂ ▸ Nat.eq_of_beq_eq_true g₁)
        have g₂ := name hb hx (Nat.eq_of_beq_eq_true g₂)
        exact g₁ ▸ g₂ ▸ A.zx
  · cases hk
    refine ⟨by omega, fun a ha => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases only h with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    · by_cases i : pos a ys = pos x ys
      · exact Absent.pos_inj (p.mem_iff.mpr ha) (p.mem_iff.mpr hx) i ▸ mx
      by_cases j : pos a ys = pos z ys
      · exact Absent.pos_inj (p.mem_iff.mpr ha) (p.mem_iff.mpr hz) j ▸ mz
      · exact between a ha (by omega) (by omega) ▸ my

end

end Cleap.Trace.Obs.FieldsEnv.Ring
