import Cleap.Bridge.REP118Faces
import Cleap.Bridge.REP120Pack
import Cleap.Tests.REP94Four

/-!
# Cleap.Tests.REP120Kinds: six-field faces of a table for seven fields, in one order (step REP120)

doc/TASK-LEAN-AFTER-1147.md; results in doc/reports/REPORT-REP120.md. The table `ws` is for the fields `0` to `6`, its pairs
run forwards, and its surplus lists all have the fields of `ms`. By step REP118 every table with long surplus lists has this
form. Each field `m` of `ms` gives a tight face, and by step REP94 this is one of six tables: `face m b`.

* `Has ws k`: the faces are those of the kind `k`, a list of missing fields with their tables. **`Normal.has_kind`**: there is one.
* **`Normal.face_only`**: each tail that lacks `m` is in the face. **`Normal.known_perm`**: so the tails that lack a field of `ms` are
  exactly the words of the kind.
* **`Normal.fits`**: two faces of a table never clash, that is, they agree on what they have in common.
* **`Normal.no_kind`**: weights by which the kind is impossible (step REP112).
* `Surplus.mirror`, `Surplus.relist`: the tails backwards, and the fields in another order.
* **`Normal.back`**, **`back_has`**: with the fields and the tails turned round, the table has the kind `turn k`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- All tails backwards. -/
theorem Surplus.mirror (S : Rest.Surplus ws xs rs) (hn : xs.Nodup) :
    Rest.Surplus (ws.map List.reverse) xs (rs.map List.reverse) where
  nodup _ h := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact Bij.nodup_back.mpr (S.nodup v hv)
  over _ h x hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact S.over v hv x (List.mem_reverse.mp hx)
  all m hm := by
    have move (l : List (List α)) : (l.map List.reverse).map (without m) = (l.map (without m)).map List.reverse := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun v _ => Bij.without_reverse ..
    rw [move, move]
    refine ((S.all m hm).map _).trans ?_
    rw [List.map_append]
    refine .append_left _ (Extra.same_perm (Extra.targets_nodup hn m)
      (nodup_map (Extra.targets_nodup hn m) fun _ _ _ _ e => List.reverse_inj.mp e) fun u => ?_)
    rw [List.mem_map, Extra.mem_targets]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h₁, h₂⟩ := Extra.mem_targets.mp hv
      exact ⟨Bij.nodup_back.mpr h₁, fun x hx => h₂ x (List.mem_reverse.mp hx)⟩
    · exact fun ⟨h₁, h₂⟩ => ⟨u.reverse, Extra.mem_targets.mpr ⟨Bij.nodup_back.mpr h₁, fun x hx =>
        h₂ x (List.mem_reverse.mp hx)⟩, List.reverse_reverse u⟩

/-- The fields in another order. -/
theorem Surplus.relist (S : Rest.Surplus ws xs rs) (hn : xs.Nodup) (P : xs.Perm ys) : Rest.Surplus ws ys rs where
  nodup := S.nodup
  over w hw x hx := P.mem_iff.mp (S.over w hw x hx)
  all m hm := (S.all m (P.mem_iff.mpr hm)).trans (.append_left _ (Extra.same_perm (Extra.targets_nodup (P.nodup_iff.mp hn) m)
    (Extra.targets_nodup hn m) fun u => by
      rw [Extra.mem_targets, Extra.mem_targets]
      exact and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (and_congr P.mem_iff Iff.rfl))))

end Cleap.Trace.Obs.FieldsEnv.Rest

namespace Cleap.Tests.REP120

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.FieldsEnv.Rest.Pack (each)
open Cleap.Trace.Obs.FieldsEnv.Absent (Word Kind Upto upto has has_iff nth mem_nth era era_eq and_iff within
  within_iff Face face_of)
open Cleap.Tests.REP74 (six tails six_tight)
open Cleap.Tests.REP94 (complete words skip skip_inj flip)

/-- What runs along a listing in order holds for each two of it in order. -/
theorem of_order {R : Nat → Nat → Prop} : ∀ {l : List Nat}, l.Pairwise (· < ·) → l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x < y → R x y
  | [], _, _, _, hx, _, _, _ => nomatch hx
  | z :: l, s, r, x, hx, y, hy, h => by
    obtain ⟨s₁, s₂⟩ := List.pairwise_cons.mp s
    obtain ⟨r₁, r₂⟩ := List.pairwise_cons.mp r
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact r₁ y ((List.mem_cons.mp hy).resolve_left (Nat.ne_of_gt h))
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (Nat.lt_asymm h (s₁ x hx')).elim
      · exact of_order s₂ r₂ x hx' y hy' h

/-- The words of the table number `b`, with the names without `m`. -/
def face (m b : Nat) : List Word := (List.range 326).map (Kind.word six 6 m b)

theorem face_eq {m b : Nat} (hm : m ≤ 6) (hb : b < 6) : face m b = (tails (nth (.leaf []) six b)).map (List.map (skip m)) := by
  have T := (six_tight _ (mem_nth (.leaf []) (l := six) hb)).1
  rw [tails, List.map_map]
  refine List.map_congr_left fun i hi => List.map_congr_left fun x hx => ?_
  have hx := T.over _ (List.mem_map_of_mem hi) x hx
  exact (by decide : ∀ m ≤ 6, ∀ x ∈ List.range 6, nth 0 (era m (Upto 6)) x = skip m x) m hm x hx

theorem face_tight {m b : Nat} (hm : m ≤ 6) (hb : b < 6) : Tight (face m b) (without m (Upto 6)) := by
  have T := (six_tight _ (mem_nth (.leaf []) (l := six) hb)).1.map (skip_inj (m := m))
  rwa [(by decide : ∀ m ≤ 6, (List.range 6).map (skip m) = without m (Upto 6)) m hm, ← face_eq hm hb] at T

/-- **The faces of the kind `k` are in the table.** -/
def Has (ws : List Word) (k : Kind) : Prop := ∀ b ∈ k, b.1 ≤ 6 ∧ b.2 < 6 ∧ ∀ v ∈ face b.1 b.2, v ∈ ws

/-- One tight table inside another one is all of it. -/
theorem tight_all {T F : List Word} {xs : List Nat} (hT : Tight T xs) (hF : Tight F xs) (h : ∀ v ∈ F, v ∈ T) {m : Nat}
    (hm : m ∈ xs) : ∀ v ∈ T, v ∈ F := fun v hv => by
  obtain ⟨w, hw, e⟩ := hF.each m hm (without m v) (without_nodup (hT.nodup v hv)) fun x hx =>
    ⟨hT.over v hv x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  exact hT.once m hm w (h w hw) v hv e ▸ hw

/-- A table as in the header. -/
structure Normal (ws rs : List Word) (ms : List Nat) : Prop where
  surplus : Rest.Surplus ws (Upto 6) rs
  empty : [] ∈ ws
  runs : Runs ws (Upto 6)
  nodup : ∀ r ∈ rs, r.Nodup
  over : ∀ r ∈ rs, ∀ x ∈ r, x ∈ Upto 6
  few : rs.length ≤ 2
  only : ∀ m ∈ ms, m ≤ 6
  common : ∀ r ∈ rs, ∀ m ∈ ms, m ∈ r

section
variable {ws rs : List Word} {ms : List Nat} (N : Normal ws rs ms)
include N

theorem Normal.tight {m : Nat} (hm : m ∈ ms) : Tight (keep (without m (Upto 6)) ws) (without m (Upto 6)) := by
  have h₂ : ∀ m ≤ 6, 2 ≤ (without m (Upto 6)).length := by decide
  exact (keep_tight N.surplus (Absent.range_nodup 7) N.empty (without_nodup (Absent.range_nodup 7))
    (fun x hx => (mem_without.mp hx).1) (h₂ m (N.only m hm))).mpr fun r hr a => (mem_without.mp (a m (N.common r hr m hm))).2 rfl

/-- **Each face is one of the six tables**, in the order of the fields. -/
theorem Normal.has_face {m : Nat} (hm : m ∈ ms) : ∃ b < 6, ∀ v ∈ face m b, v ∈ ws := by
  have T := N.tight hm
  obtain ⟨q, b, p, r, hb, hq⟩ := face_of complete (N.only m hm) T
  have R := runs_keep N.runs (ts := without m (Upto 6)) List.filter_sublist
  cases T.runs_unique p (fun x hx => p.mem_iff.mp hx) r R
  refine ⟨b, hb, fun v hv => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  have := (mem_keep.mp (hq i)).1
  rwa [← era_eq] at this

/-- **So the table has a kind.** -/
theorem Normal.has_kind : ∃ k : Kind, k.map (·.1) = ms ∧ Has ws k := by
  have go : ∀ ns : List Nat, (∀ m ∈ ns, m ∈ ms) → ∃ k : Kind, k.map (·.1) = ns ∧ Has ws k := by
    intro ns
    induction ns with
    | nil => exact fun _ => ⟨[], rfl, nofun⟩
    | cons m ns ih =>
      intro h
      obtain ⟨k, e, hk⟩ := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
      have hm := h m List.mem_cons_self
      obtain ⟨b, hb, hv⟩ := N.has_face hm
      exact ⟨(m, b) :: k, congrArg (m :: ·) e, fun c hc => (List.mem_cons.mp hc).elim (· ▸ ⟨N.only m hm, hb, hv⟩) (hk c)⟩
  exact go ms fun _ h => h

theorem Normal.in_face {m : Nat} {v : Word} : v ∈ keep (without m (Upto 6)) ws ↔ v ∈ ws ∧ m ∉ v := by
  refine mem_keep.trans (and_congr_right fun hv => ⟨fun h hm => (mem_without.mp (h m hm)).2 rfl, fun h x hx =>
    mem_without.mpr ⟨N.surplus.over v hv x hx, fun e => h (e ▸ hx)⟩⟩)

/-- **Each tail that lacks a missing field is in its face.** -/
theorem Normal.face_only {m b : Nat} (hm : m ∈ ms) (hb : b < 6) (h : ∀ v ∈ face m b, v ∈ ws) {v : Word} :
    v ∈ face m b ↔ v ∈ ws ∧ m ∉ v := by
  have hm₆ := N.only m hm
  have F := face_tight hm₆ hb
  obtain ⟨c, hc⟩ : ∃ c, c ∈ without m (Upto 6) := (by decide : ∀ m ≤ 6, ∃ c ∈ Upto 6, c ∈ without m (Upto 6)) m hm₆ |>.imp
    fun _ h => h.2
  have sub : ∀ v ∈ face m b, v ∈ keep (without m (Upto 6)) ws := fun v hv => mem_keep.mpr ⟨h v hv, F.over v hv⟩
  exact ⟨fun hv => N.in_face.mp (sub v hv), fun hv => tight_all (N.tight hm) F sub hc v (N.in_face.mpr hv)⟩

/-- A tail that lacks a field of `ms` is there once. -/
theorem Normal.once {m : Nat} (hm : m ∈ ms) : (ws.filter fun v => !has m v).Nodup := by
  refine (List.nodup_iff_count.mpr fun v => ?_)
  by_cases h : v ∈ ws.filter fun v => !has m v
  · obtain ⟨hv, h⟩ := List.mem_filter.mp h
    have e₁ : (ws.filter fun v => !has m v).count v = ws.count v := List.count_filter h
    have hv' : v ∈ keep (without m (Upto 6)) ws := N.in_face.mpr ⟨hv, fun h' => by rw [has_iff.mpr h'] at h; cases h⟩
    have e₂ : (keep (without m (Upto 6)) ws).count v = ws.count v := List.count_filter (List.mem_filter.mp hv').2
    rw [e₁, ← e₂]
    exact List.nodup_iff_count.mp (N.tight hm).distinct v
  · rw [List.count_eq_zero.mpr h]; decide

/-- Whether a tail lacks one of the missing fields. -/
def lacks (k : Kind) (v : Word) : Bool := k.any fun b => !has b.1 v

/-- **The tails that lack a missing field are the words of the kind.** -/
theorem Normal.known_perm : ∀ {k : Kind} (seen : List Nat), (∀ b ∈ k, b.1 ∈ ms) → Has ws k →
    (ws.filter fun v => seen.all (has · v) && lacks k v).Perm (words seen k)
  | [], seen, _, _ => by
    exact .of_eq (Extra.filter_no fun v _ => Bool.and_false _)
  | (m, b) :: k, seen, hm, h => by
    obtain ⟨_, hb, hv⟩ := h (m, b) List.mem_cons_self
    have hm₀ := hm (m, b) List.mem_cons_self
    refine (List.filter_append_perm (fun v => !has m v) _).symm.trans (.append ?_ ?_)
    · rw [List.filter_filter]
      refine Extra.same_perm ((face_tight (N.only m hm₀) hb).distinct.sublist List.filter_sublist) ?_ fun v => ?_
      · refine (N.once hm₀).sublist ?_
        rw [← List.filter_filter]; exact List.filter_sublist.filter _ |>.trans (.refl _)
      · rw [List.mem_filter, List.mem_filter]
        show _ ↔ v ∈ face m b ∧ _
        rw [N.face_only hm₀ hb hv, ← has_iff]
        unfold lacks
        rw [List.any_cons]
        show v ∈ ws ∧ (!has m v && (seen.all (has · v) && (!has m v || _))) = true ↔ (v ∈ ws ∧ ¬ has m v = true) ∧ _
        cases has m v <;> cases seen.all (has · v) <;> simp
    · rw [List.filter_filter]
      refine .trans (.of_eq (List.filter_congr fun v _ => ?_)) (known_perm (m :: seen)
        (fun b hb => hm b (List.mem_cons_of_mem _ hb)) fun b hb => h b (List.mem_cons_of_mem _ hb))
      unfold lacks
      rw [List.all_cons, List.any_cons]
      cases has m v <;> cases seen.all (has · v) <;> rfl

end

/-! ## Two faces -/

/-- Whether the word `i` of the face `a` and the word `j` of the face `b` are different, but the same without `c`, and the
first one lacks the field that is missing in `b`. -/
def clash (a b : Nat × Nat) (i j c : Nat) : Bool :=
  let v := Kind.word six 6 a.1 a.2 i
  let w := Kind.word six 6 b.1 b.2 j
  Nat.ble c 6 && !Nat.beq b.1 c && !has b.1 v && Nat.blt i 326 && Nat.blt j 326 && Absent.same (era c v) (era c w) &&
    !Absent.same v w

/-- **Two faces of one table never clash.** -/
theorem Normal.fits {ws rs : List Word} {ms : List Nat} (N : Normal ws rs ms) {k : Kind} (h : Has ws k) {a b : Nat × Nat}
    (ha : a ∈ k) (hb : b ∈ k) (hm : b.1 ∈ ms) (i j c : Nat) : clash a b i j c = false := by
  cases e : clash a b i j c with
  | false => rfl
  | true =>
    obtain ⟨e, h₇⟩ := and_iff.mp e
    obtain ⟨e, h₆⟩ := and_iff.mp e
    obtain ⟨e, h₅⟩ := and_iff.mp e
    obtain ⟨e, h₄⟩ := and_iff.mp e
    obtain ⟨e, h₃⟩ := and_iff.mp e
    obtain ⟨h₁, h₂⟩ := and_iff.mp e
    have hb' := h b hb
    have hv := (h a ha).2.2 _ (List.mem_map_of_mem (List.mem_range.mpr (Nat.le_of_ble_eq_true h₄)))
    have hw : _ ∈ face b.1 b.2 := List.mem_map_of_mem (List.mem_range.mpr (Nat.le_of_ble_eq_true h₅))
    have hv := (N.face_only hm hb'.2.1 hb'.2.2).mpr ⟨hv, fun h => by rw [has_iff.mpr h] at h₃; cases h₃⟩
    have e := Absent.same_iff.mp h₆
    rw [era_eq, era_eq] at e
    have ne : c ≠ b.1 := fun e => by rw [e, Nat.beq_refl] at h₂; cases h₂
    have := (face_tight hb'.1 hb'.2.1).once c (mem_without.mpr ⟨upto.mpr (Nat.le_of_ble_eq_true h₁), ne⟩) _ hv _ hw e
    rw [Absent.same_iff.mpr this] at h₇; cases h₇

/-! ## Weights that exclude a kind -/

/-- **No table has a kind that weighs too little.** `y` are any weights. -/
theorem Normal.no_kind {ws rs : List Word} {k : Kind} (N : Normal ws rs (k.map (·.1))) (h : Has ws k) {y : Nat → Word → Int}
    {s : Nat} (bound : ∀ v : Word, v.Nodup → (∀ x ∈ v, x ∈ Upto 6) → (∀ m ∈ k.map (·.1), m ∈ v) →
      -(s : Int) ≤ weigh y (Upto 6) v ∧ weigh y (Upto 6) v ≤ 0)
    (heavy : total (weigh y (Upto 6)) (words [] k) + s * 2 < load y (Upto 6)) : False := by
  have p := (List.filter_append_perm (lacks k) ws).symm
  have q : (ws.filter (lacks k)).Perm (words [] k) := N.known_perm [] (fun b hb => List.mem_map_of_mem hb) h
  have b := N.surplus.prune y p (s := s) (fun v hv => ?_) fun r hr => (bound r (N.nodup r hr) (N.over r hr) (N.common r hr)).1
  · rw [total_perm q] at b
    have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr N.few) (Int.natCast_nonneg s)
    have e : ((2 : Nat) : Int) = 2 := rfl
    rw [e] at this
    omega
  · obtain ⟨hv, n⟩ := List.mem_filter.mp hv
    refine (bound v (N.surplus.nodup v hv) (N.surplus.over v hv) fun m hm => ?_).2
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    refine has_iff.mp (Decidable.byContradiction fun e => ?_)
    have : lacks k v = true := List.any_eq_true.mpr ⟨b, hb, by rw [Bool.eq_false_iff.mpr e]; rfl⟩
    rw [this] at n; cases n

/-! ## The other direction -/

/-- The table that a table is backwards. -/
def turned : List Nat := [0, 2, 1, 5, 4, 3]

/-- The kind that a kind is backwards. -/
def turn (k : Kind) : Kind := (k.map fun b => (6 - b.1, nth 0 turned b.2)).reverse

/-- Whether the faces without `m` backwards are faces without `6 - m`. -/
def turnsOk (m : Nat) : Bool :=
  (List.range 6).all fun b => within 7 (face (6 - m) (nth 0 turned b)) ((face m b).map flip)

theorem turns₀ : turnsOk 0 = true := by decide +kernel
theorem turns₁ : turnsOk 1 = true := by decide +kernel
theorem turns₂ : turnsOk 2 = true := by decide +kernel
theorem turns₃ : turnsOk 3 = true := by decide +kernel
theorem turns₄ : turnsOk 4 = true := by decide +kernel
theorem turns₅ : turnsOk 5 = true := by decide +kernel
theorem turns₆ : turnsOk 6 = true := by decide +kernel

theorem faces_turned : ∀ m ∈ Upto 6, turnsOk m = true := each ⟨turns₀, turns₁, turns₂, turns₃, turns₄, turns₅, turns₆⟩

theorem flip_names : ∀ x ∈ Upto 6, ∀ y ∈ Upto 6, 6 - x = 6 - y → x = y := by decide

/-- **The table backwards** has this form too. -/
theorem Normal.back {ws rs : List Word} {ms : List Nat} (N : Normal ws rs ms) :
    Normal (ws.map flip) (rs.map flip) ((ms.map (6 - ·)).reverse) := by
  have hn := Absent.range_nodup 7
  have e : ∀ l : List Word, l.map flip = (l.map (List.map (6 - ·))).map List.reverse := fun l => (List.map_map ..).symm
  have P : ((Upto 6).map (6 - ·)).Perm (Upto 6) := .trans (.of_eq (by decide)) (List.reverse_perm (Upto 6))
  have S := ((N.surplus.map hn N.over flip_names).mirror (P.nodup_iff.mpr hn)).relist (P.nodup_iff.mpr hn) P
  rw [← e, ← e] at S
  refine ⟨S, List.mem_map.mpr ⟨[], N.empty, rfl⟩, ?_, fun r₀ h₀ => ?_, fun r₀ h₀ x hx => ?_, by rw [List.length_map]; exact N.few,
    fun m hm => ?_, fun r₀ h₀ m₀ hm₀ => ?_⟩
  · have R := N.runs
    have : ∀ x ∈ Upto 6, ∀ y ∈ Upto 6, x < y → [x, y] ∈ ws.map flip := fun x hx y hy l => by
      have hx' := upto.mp hx
      have hy' := upto.mp hy
      have h : ∀ x ≤ 6, ∀ y ≤ 6, x < y → [x, y] ∈ ws := fun x hx y hy =>
        of_order (by decide) R x (upto.mpr hx) y (upto.mpr hy)
      refine List.mem_map.mpr ⟨[6 - y, 6 - x], h _ (Nat.sub_le ..) _ (Nat.sub_le ..) (by omega), ?_⟩
      show [6 - (6 - x), 6 - (6 - y)] = _
      rw [Nat.sub_sub_self hx', Nat.sub_sub_self hy']
    exact List.Pairwise.imp_of_mem (fun hx hy l => this _ hx _ hy l) (by decide : (Upto 6).Pairwise (· < ·))
  · obtain ⟨r, h, rfl⟩ := List.mem_map.mp h₀
    exact Bij.nodup_back.mpr (nodup_names flip_names (N.nodup r h) (N.over r h))
  · obtain ⟨r, h, rfl⟩ := List.mem_map.mp h₀
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact upto.mpr (Nat.sub_le ..)
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
    exact Nat.sub_le ..
  · obtain ⟨r, h, rfl⟩ := List.mem_map.mp h₀
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm₀)
    exact List.mem_reverse.mpr (List.mem_map_of_mem (N.common r h m hm))

/-- **And the kind backwards.** -/
theorem back_has {ws : List Word} {k : Kind} (h : Has ws k) : Has (ws.map flip) (turn k) := fun c hc => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
  obtain ⟨h₁, h₂, h₃⟩ := h b hb
  refine ⟨Nat.sub_le .., (by decide : ∀ b < 6, nth 0 turned b < 6) _ h₂, fun v hv => ?_⟩
  have w := List.all_eq_true.mp (faces_turned _ (upto.mpr h₁)) _ (List.mem_range.mpr h₂)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (within_iff (by decide) w v hv)
  exact List.mem_map_of_mem (h₃ u hu)

end Cleap.Tests.REP120
