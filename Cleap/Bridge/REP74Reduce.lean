import Cleap.Bridge.REP74Sound

/-!
# Cleap.Bridge.REP74Reduce: from any table to the checked cases (step REP74)

doc/TASK-LEAN-AFTER-867.md.

* **`Complete`: the premise.** Each tight table for the letters below `n` whose pairs run forwards is one of the tables
  given. For six letters step REP62 is about this.
* **`normal_form`**: the letters can be named so that the absent word begins with `n`, and the pairs of the others run
  forwards. This also covers the case where the face without a middle letter has the other two in reverse order.
* `faces_there`: then the face without `n` is one of the tables as it stands, and each other face is one of the tables with
  `n` put in at some place (`choices`).
* **`Plan.covers`**: so the faces are in one of the lists of the plan. With five letters or more there is none.
* **`absent_empty`, `absent_nil`**: if all checks succeed, only the empty tail can be the absent one.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Absent

/-! ## Lists of numbers, without the axiom of choice -/

theorem range_lt : ∀ n : Nat, (List.range n).Pairwise (· < ·)
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ]
    exact List.pairwise_append.mpr ⟨range_lt n, List.pairwise_cons.mpr ⟨nofun, .nil⟩, fun a ha b hb =>
      List.mem_singleton.mp hb ▸ List.mem_range.mp ha⟩

theorem range_nodup (n : Nat) : (List.range n).Nodup := (range_lt n).imp Nat.ne_of_lt

theorem perm_of : ∀ {a b : Word}, a.Nodup → b.Nodup → (∀ x, x ∈ a ↔ x ∈ b) → a.Perm b
  | [], [], _, _, _ => .nil
  | [], y :: _, _, _, h => nomatch (h y).mpr List.mem_cons_self
  | x :: a, b, ha, hb, h => by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((h x).mp List.mem_cons_self)
    obtain ⟨hx, ha⟩ := List.nodup_cons.mp ha
    obtain ⟨hx', hb⟩ := List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hb)
    refine ((perm_of ha hb fun y => ?_).cons x).trans List.perm_middle.symm
    have e := (h y).trans List.perm_middle.mem_iff
    rw [List.mem_cons, List.mem_cons] at e
    exact ⟨fun hy => (e.mp (.inr hy)).resolve_left fun z => hx (z ▸ hy),
      fun hy => (e.mpr (.inr hy)).resolve_left fun z => hx' (z ▸ hy)⟩

/-! ## One face in normal order -/

theorem nth_move {r : Word} : ∀ {q : Word} {s : Nat} {x : Nat}, x ∈ q →
    ∃ i, move (q ++ r) (List.range' s (q ++ r).length) x = s + i ∧ nth 0 q i = x
  | y :: q, s, x, h => by
    show ∃ i, (if x = y then s else move (q ++ r) (List.range' (s + 1) (q ++ r).length) x) = s + i ∧ _
    by_cases e : x = y
    · exact ⟨0, ite_eq_left e, e.symm⟩
    · obtain ⟨i, h₁, h₂⟩ := nth_move (r := r) (s := s + 1) ((List.mem_cons.mp h).resolve_left e)
      exact ⟨i + 1, by rw [ite_eq_right e, h₁, Nat.add_assoc, Nat.add_comm 1 i], h₂⟩

theorem ren_back {f : Nat → Nat} {q : Word} : ∀ {v : Word}, (∀ x ∈ v, nth 0 q (f x) = x) → ren q (v.map f) = v
  | [], _ => rfl
  | x :: v, h => by
    show nth 0 q (f x) :: ren q (v.map f) = _
    rw [h x List.mem_cons_self, ren_back fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **The premise**: each normal tight table for the letters below `n` has all words of one of the tables `ts`. -/
def Complete (ts : List (Tree Word)) (n : Nat) : Prop :=
  ∀ ws : List Word, Tight ws (List.range n) → Runs ws (List.range n) →
    ∃ b < ts.length, ∀ i, (nth (.leaf []) ts b).at i ∈ ws

/-- A tight table for all letters up to `n` but `j`: the order `q` in which its pairs run, and the function that gives the
letters the names `0`, `1`, … in this order, and `j` the name `n`. -/
theorem order {T : List Word} {n j : Nat} (hj : j ≤ n) (h : Tight T (without j (Upto n))) :
    ∃ (q : Word) (f : Nat → Nat), q.Perm (without j (Upto n)) ∧ Runs T q ∧ (∀ x y, f x = f y → x = y) ∧ f j = n ∧
      q.map f = List.range n ∧ (∀ x ∈ q, nth 0 q (f x) = x) := by
  have hn : (Upto n).Nodup := (range_nodup _)
  have p := arrange_perm T (without j (Upto n))
  have r := h.arrange_runs (without_nodup hn) fun _ h => h
  generalize arrange T (without j (Upto n)) = q at p r
  have hq : q.Nodup := p.nodup_iff.mpr (without_nodup hn)
  have hjq : j ∉ q := fun h => (mem_without.mp (p.mem_iff.mp h)).2 rfl
  have hL : (q ++ [j]).Nodup := List.nodup_append.mpr ⟨hq, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,
    fun a ha b hb e => hjq (List.mem_singleton.mp hb ▸ e ▸ ha)⟩
  have hl : q.length = n := by
    have := without_length hn (upto.mpr hj)
    rw [← p.length_eq, List.length_range] at this
    exact Nat.succ.inj this
  have hl' : (q ++ [j]).length = (Upto n).length := by
    rw [List.length_append, List.length_range, hl]; rfl
  have P : (q ++ [j]).Perm (Upto n) := by
    refine perm_of hL hn fun x => ?_
    rw [List.mem_append, p.mem_iff, mem_without, List.mem_singleton]
    constructor
    · rintro (h | rfl)
      · exact h.1
      · exact upto.mpr hj
    · intro h
      by_cases e : x = j
      · exact .inr e
      · exact .inl ⟨h, e⟩
  have m := move_list hl' hL
  have e : Upto n = List.range n ++ [n] := List.range_succ
  rw [List.map_append, e] at m
  obtain ⟨m₁, m₂⟩ := List.append_inj m (by rw [List.length_map, List.length_range, hl])
  refine ⟨q, _, p, r, move_inj P hn, ?_, ?_, fun x hx => ?_⟩
  · rw [e]; exact (List.cons.inj m₂).1
  · rw [e]; exact m₁
  · obtain ⟨i, h₁, h₂⟩ := nth_move (r := [j]) (s := 0) hx
    have : move (q ++ [j]) (Upto n) x = i := by
      rw [show Upto n = List.range' 0 (q ++ [j]).length by rw [hl', List.length_range]; exact List.range_eq_range', h₁,
          Nat.zero_add]
    rw [this, h₂]

theorem runs_map {T : List Word} {q : Word} {f : Nat → Nat} (h : Runs T q) : Runs (T.map (List.map f)) (q.map f) :=
  List.pairwise_map.mpr (h.imp fun h => List.mem_map.mpr ⟨_, h, rfl⟩)

theorem runs_mono {T T' : List Word} {q : Word} (h : Runs T q) (hs : ∀ v ∈ T, v ∈ T') : Runs T' q := h.imp (hs _)

theorem face_of {ts : List (Tree Word)} {n : Nat} (C : Complete ts n) {T : List Word} {j : Nat} (hj : j ≤ n)
    (h : Tight T (without j (Upto n))) : ∃ (q : Word) (b : Nat), q.Perm (without j (Upto n)) ∧ Runs T q ∧ b < ts.length ∧
      ∀ i, Face.at ts ⟨b, q⟩ i ∈ T := by
  obtain ⟨q, f, p, r, hf, _, m, inv⟩ := order hj h
  have t := (h.congr fun x => p.symm.mem_iff).map hf
  rw [m] at t
  obtain ⟨b, hb, hT⟩ := C _ t (m ▸ runs_map r)
  refine ⟨q, b, p, r, hb, fun i => ?_⟩
  obtain ⟨v, hv, e⟩ := List.mem_map.mp (hT i)
  show ren q _ ∈ T
  rw [← e, ren_back fun x hx => inv x (p.mem_iff.mpr (h.over v hv x hx))]
  exact hv

/-! ## The absent word begins with the last letter, and the others run in order -/

theorem range_without {n : Nat} : without n (Upto n) = List.range n := by
  show without n (List.range (n + 1)) = _
  rw [List.range_succ, without, List.filter_append, List.filter_cons, decide_eq_true rfl]
  show List.filter _ (List.range n) ++ [] = _
  rw [List.append_nil]
  exact without_self fun h => Nat.lt_irrefl n (List.mem_range.mp h)

theorem normal_form {n : Nat} {ws : List Word} {g : Nat} {w : Word} (S : Surplus ws (g :: w) (Upto n)) (hg : g ≤ n) :
    ∃ (f : Nat → Nat) (ws' : List Word), (∀ x y, f x = f y → x = y) ∧ Surplus ws' (n :: w.map f) (Upto n) ∧
      Runs ws' (List.range n) ∧ (∀ x ≤ n, f x ≤ n) ∧ f g = n := by
  have T := S.face (i := g) List.mem_cons_self (ys := without g (Upto n)) fun y hy => mem_without.mp hy
  obtain ⟨q, f, p, r, hf, hgn, m, _⟩ := order hg T
  have hx : ∀ x, x ∈ (Upto n).map f ↔ x ∈ Upto n := by
    have a : ∀ x ∈ (Upto n).map f, x ∈ Upto n := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      by_cases e : y = g
      · rw [e, hgn]; exact upto.mpr (Nat.le_refl n)
      · have : f y ∈ q.map f := List.mem_map_of_mem (p.mem_iff.mpr (mem_without.mpr ⟨hy, e⟩))
        rw [m] at this
        exact upto.mpr (Nat.le_of_lt (List.mem_range.mp this))
    refine fun x => ⟨a x, fun h => ?_⟩
    rcases Nat.lt_or_eq_of_le (upto.mp h) with h | e
    · have : x ∈ q.map f := m ▸ List.mem_range.mpr h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
      exact List.mem_map_of_mem (mem_without.mp (p.mem_iff.mp hy)).1
    · rw [e, ← hgn]; exact List.mem_map_of_mem (hgn.symm ▸ upto.mpr hg)
  have S' := (S.map hf).congr hx
  rw [List.map_cons, hgn] at S'
  refine ⟨f, _, hf, S', ?_, fun x h => upto.mp ((hx _).mp (List.mem_map_of_mem (upto.mpr h))), hgn⟩
  have := runs_map (f := f) (runs_mono r fun v hv => (mem_keep.mp hv).1)
  rwa [m] at this

/-! ## The faces are among the lists of the plan -/

section
variable {ts : List (Tree Word)} {n : Nat} {ws : List Word} {w : Word}

theorem known_iff {fs : List Face} (he : [] ∈ ws) : Known ts ws fs ↔ ∀ f ∈ fs, ∀ i, f.at ts i ∈ ws := by
  constructor
  · intro K f hf i
    induction fs with
    | nil => cases hf
    | cons g fs ih =>
      rcases List.mem_cons.mp hf with rfl | hf
      · exact K 0 i
      · exact ih (fun k => K (k + 1)) hf
  · intro K k
    induction fs generalizing k with
    | nil => exact fun _ => he
    | cons g fs ih =>
      cases k with
      | zero => exact K g List.mem_cons_self
      | succ k => exact ih (fun f hf => K f (List.mem_cons_of_mem _ hf)) k

theorem sameFaces_iff : ∀ {a b : List Face}, sameFaces a b = true → a = b
  | [], [], _ => rfl
  | ⟨_, _⟩ :: _, ⟨_, _⟩ :: _, h => by
    obtain ⟨h, h₃⟩ := and_iff.mp h
    obtain ⟨h₁, h₂⟩ := and_iff.mp h
    cases beq_iff.mp h₁
    cases same_iff.mp h₂
    exact congrArg _ (sameFaces_iff h₃)

theorem sameLists_iff : ∀ {a b : List (List Face)}, sameLists a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    rw [sameFaces_iff (and_iff.mp h).1, sameLists_iff (and_iff.mp h).2]

theorem mem_above {j k : Nat} : k ∈ above n j ↔ k < n ∧ j < k := by
  unfold above
  rw [List.mem_filter, List.mem_range]
  exact and_congr Iff.rfl ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

variable (C : Complete ts n) (S : Surplus ws (n :: w) (Upto n)) (R : Runs ws (List.range n))
include R

/-- The order of a face without `j`: the last letter is put in somewhere, the others run as they do. -/
theorem face_order {j : Nat} (hj : j < n) {q : Word} (p : q.Perm (without j (Upto n)))
    (r : Runs ws q) (T : Tight (keep (List.range n) ws) (List.range n)) : q ∈ puts n (era j (List.range n)) := by
  have hq : q.Nodup := p.nodup_iff.mpr (without_nodup (range_nodup _))
  have mem {x : Nat} : x ∈ q ↔ x ≤ n ∧ x ≠ j := p.mem_iff.trans (mem_without.trans (and_congr upto Iff.rfl))
  have sub {l : Word} (hl : ∀ x ∈ l, x < n) (h : Runs ws l) : Runs (keep (List.range n) ws) l :=
    h.imp_of_mem fun hx hy h => mem_keep.mpr ⟨h, fun z hz => List.mem_range.mpr <| by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hl _ hx
      · exact List.mem_singleton.mp hz ▸ hl _ hy⟩
  have h₁ : ∀ x ∈ without n q, x < n := fun x hx =>
    Nat.lt_of_le_of_ne (mem.mp (mem_without.mp hx).1).1 (mem_without.mp hx).2
  have h₂ : ∀ x ∈ without j (List.range n), x < n := fun x hx => List.mem_range.mp (mem_without.mp hx).1
  have e : without n q = without j (List.range n) := by
    refine T.runs_unique ?_ (fun x hx => List.mem_range.mpr (h₁ x hx)) (sub h₁ (r.sublist List.filter_sublist))
      (sub h₂ (R.sublist List.filter_sublist))
    refine perm_of (without_nodup hq) (without_nodup (range_nodup n)) fun x => ?_
    constructor
    · exact fun hx => mem_without.mpr ⟨List.mem_range.mpr (h₁ x hx), (mem.mp (mem_without.mp hx).1).2⟩
    · exact fun hx => mem_without.mpr ⟨mem.mpr ⟨Nat.le_of_lt (h₂ x hx), (mem_without.mp hx).2⟩, Nat.ne_of_lt (h₂ x hx)⟩
  rw [era_eq]
  rcases put_in hq e with h | ⟨a, b, h, rfl⟩
  · exact absurd (h ▸ mem.mpr ⟨Nat.le_refl n, Nat.ne_of_gt hj⟩ : n ∈ without j (List.range n)) fun h =>
      Nat.lt_irrefl n (List.mem_range.mp (mem_without.mp h).1)
  · rw [h]; exact mem_puts

include C S

theorem faces_there : ∃ a < ts.length, (∀ i, (base n a).at ts i ∈ ws) ∧
    ∀ j ∈ w, j < n → ∃ f ∈ choices ts.length n j, ∀ i, f.at ts i ∈ ws := by
  have T := S.face (i := n) List.mem_cons_self (ys := List.range n) fun y hy =>
    ⟨upto.mpr (Nat.le_of_lt (List.mem_range.mp hy)), Nat.ne_of_lt (List.mem_range.mp hy)⟩
  have R' : Runs (keep (List.range n) ws) (List.range n) := List.Pairwise.imp_of_mem (fun hx hy h =>
    mem_keep.mpr ⟨h, fun z hz => (List.mem_cons.mp hz).elim (· ▸ hx) fun hz => List.mem_singleton.mp hz ▸ hy⟩) R
  obtain ⟨q, a, p, r, ha, hq⟩ := face_of C (Nat.le_refl n) (range_without.symm ▸ T)
  rw [range_without] at p r hq
  have : q = List.range n := T.runs_unique p (fun x hx => p.mem_iff.mp hx) r R'
  subst this
  refine ⟨a, ha, fun i => (mem_keep.mp (hq i)).1, fun j hj hn => ?_⟩
  have T' := S.face (i := j) (List.mem_cons_of_mem _ hj) (ys := without j (Upto n)) fun y hy => mem_without.mp hy
  obtain ⟨q, b, p, r, hb, hq⟩ := face_of C (Nat.le_of_lt hn) T'
  refine ⟨⟨b, q⟩, List.mem_flatMap.mpr ⟨q, face_order R hn p (runs_mono r fun v hv => (mem_keep.mp hv).1) T,
    List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩⟩, fun i => (mem_keep.mp (hq i)).1⟩

omit C S R

/-! ## The lists of the plan -/

variable {p : Plan}

theorem mem_more {l : List (List Face)} {m : Nat} {fs : List Face} {g : Face} (h : fs ∈ l) (hg : g ∈ p.near' (first fs) m) :
    fs ++ [g] ∈ p.more l m :=
  List.mem_flatMap.mpr ⟨fs, h, List.mem_map.mpr ⟨g, hg, rfl⟩⟩

/-- The list `l` has faces that the table contains, with the table `a` in front. -/
def There (ts : List (Tree Word)) (ws : List Word) (a : Nat) (l : List (List Face)) : Prop :=
  ∃ fs ∈ l, first fs = a ∧ Known ts ws fs

theorem First.append {fs : List Face} {a : Nat} {g : Face} (h : first fs = a) (ne : fs ≠ []) : first (fs ++ [g]) = a := by
  match fs, ne with
  | _ :: _, _ => exact h

/-- Words of three letters and more: the lists for the other letters, in their order. -/
theorem Plan.grow (S : Surplus ws (n :: w) (Upto n)) {a m : Nat} {l l' : List (List Face)} {js : List Nat}
    {hs : List (Option Hint)} (hj : ∀ j ∈ js, j ∈ n :: w)
    (ok : sameLists (sift ts n js (p.more l m) hs) l' = true) (h : There ts ws a l) (ne : ∀ fs ∈ l, fs ≠ [])
    (hg : ∃ g ∈ p.near' a m, ∀ i, g.at ts i ∈ ws) : There ts ws a l' := by
  obtain ⟨fs, hfs, rfl, K⟩ := h
  obtain ⟨g, hg, Kg⟩ := hg
  have K' : Known ts ws (fs ++ [g]) := (known_iff S.empty).mpr fun f hf => by
    rcases List.mem_append.mp hf with hf | hf
    · exact (known_iff S.empty).mp K f hf
    · exact List.mem_singleton.mp hf ▸ Kg
  exact ⟨_, sameLists_iff ok ▸ sift_sound S hj K' (mem_more hfs hg), First.append rfl (ne fs hfs), K'⟩

theorem ne_more {l : List (List Face)} {m : Nat} : ∀ fs ∈ p.more l m, fs ≠ [] := fun fs h => by
  obtain ⟨gs, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
  exact fun e => nomatch (List.append_eq_nil_iff.mp e).2

theorem sift_sub {is : Word} {fs : List Face} : ∀ {l : List (List Face)} {hs : List (Option Hint)},
    fs ∈ sift ts n is l hs → fs ∈ l
  | _ :: _, [], h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sift_sub h)
  | _ :: _, none :: _, h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sift_sub h)
  | gs :: _, some o :: _, h => by
    unfold sift at h
    cases c : o.ok ts n is gs with
    | true => rw [c] at h; exact List.mem_cons_of_mem _ (sift_sub h)
    | false =>
      rw [c] at h
      exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sift_sub h)

theorem ne_of {is : Word} {l l' : List (List Face)} {m : Nat} {hs : List (Option Hint)}
    (ok : sameLists (sift ts n is (p.more l m) hs) l' = true) : ∀ fs ∈ l', fs ≠ [] :=
  sameLists_iff ok ▸ fun fs h => ne_more fs (sift_sub h)

/-- All checks of the plan. -/
structure Plan.Ok (ts : List (Tree Word)) (n : Nat) (p : Plan) : Prop where
  near : p.nearOk ts n = true
  two : p.twoOk ts n = true
  three : p.threeOk ts n = true
  four : p.fourOk ts n = true

theorem all_range {f : Nat → Bool} (h : (List.range n).all f = true) {j : Nat} (hj : j < n) : f j = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem all_above {f : Nat → Bool} {j : Nat} (h : (above n j).all f = true) {k : Nat} (hk : k < n) (hjk : j < k) :
    f k = true := List.all_eq_true.mp h k (mem_above.mpr ⟨hk, hjk⟩)

/-- **The plan covers each table**: with faces for two or three letters, and never for four. -/
theorem Plan.covers (ok : p.Ok ts n) (C : Complete ts n) (S : Surplus ws (n :: w) (Upto n)) (R : Runs ws (List.range n)) :
    (∀ j k, j ∈ w → k ∈ w → j < k → k < n → ∃ fs ∈ p.two' j k, Known ts ws fs) ∧
    (∀ j k m, j ∈ w → k ∈ w → m ∈ w → j < k → k < m → m < n → ∃ fs ∈ p.three' j k m, Known ts ws fs) ∧
    (∀ j k m l, j ∈ w → k ∈ w → m ∈ w → l ∈ w → j < k → k < m → m < l → l < n → False) := by
  obtain ⟨a, ha, Ka, F⟩ := faces_there C S R
  have near : ∀ j ∈ w, j < n → ∃ g ∈ p.near' a j, ∀ i, g.at ts i ∈ ws := fun j hj hn => by
    obtain ⟨f, hf, Kf⟩ := F j hj hn
    have K : Known ts ws [base n a, f] := (known_iff S.empty).mpr fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Ka
      · exact List.mem_singleton.mp hg ▸ Kf
    have mem : [base n a, f] ∈ (choices ts.length n j).map fun f => [base n a, f] := List.mem_map.mpr ⟨f, hf, rfl⟩
    have := sift_sound (n := n) (inside := [n, j]) (hs := nth [] (nth [] p.nearHints a) j) S (fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_singleton.mp hi ▸ List.mem_cons_of_mem _ hj) K mem
    rw [sameLists_iff (all_range (all_range ok.near ha) hn)] at this
    obtain ⟨g, hg, e⟩ := List.mem_map.mp this
    exact ⟨f, (List.cons.inj (List.cons.inj e).2).1 ▸ hg, Kf⟩
  have one : ∀ j ∈ w, j < n → There ts ws a (p.one ts n j) := fun j hj hn => by
    obtain ⟨g, hg, Kg⟩ := near j hj hn
    refine ⟨_, List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨g, hg, rfl⟩⟩, rfl,
      (known_iff S.empty).mpr fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Ka
    · exact List.mem_singleton.mp hf ▸ Kg
  have inw {js : List Nat} (h : ∀ j ∈ js, j ∈ w) : ∀ j ∈ n :: js, j ∈ n :: w := fun j hj =>
    (List.mem_cons.mp hj).elim (· ▸ List.mem_cons_self) fun hj => List.mem_cons_of_mem _ (h j hj)
  have two : ∀ j k, j ∈ w → k ∈ w → j < k → k < n → There ts ws a (p.two' j k) := fun j k hj hk h h' =>
    Plan.grow S (inw (by simpa using And.intro hj hk)) (all_above (all_range ok.two (Nat.lt_trans h h')) h' h)
      (one j hj (Nat.lt_trans h h')) (fun fs hf => by
        obtain ⟨_, _, hf⟩ := List.mem_flatMap.mp hf
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
        exact nofun) (near k hk h')
  have okTwo {j k} (h : j < k) (h' : k < n) := all_above (all_range ok.two (Nat.lt_trans h h')) h' h
  have okThree {j k m} (h : j < k) (h' : k < m) (h'' : m < n) :=
    all_above (all_above (all_range ok.three (Nat.lt_trans h (Nat.lt_trans h' h''))) (Nat.lt_trans h' h'') h) h'' h'
  have three : ∀ j k m, j ∈ w → k ∈ w → m ∈ w → j < k → k < m → m < n → There ts ws a (p.three' j k m) :=
    fun j k m hj hk hm h h' h'' =>
      Plan.grow S (inw (by simpa using And.intro hj (And.intro hk hm))) (okThree h h' h'')
        (two j k hj hk h (Nat.lt_trans h' h'')) (ne_of (okTwo h (Nat.lt_trans h' h''))) (near m hm h'')
  refine ⟨fun j k hj hk h h' => ?_, fun j k m hj hk hm h h' h'' => ?_, fun j k m l hj hk hm hl h h' h'' h₃ => ?_⟩
  · obtain ⟨fs, hf, _, K⟩ := two j k hj hk h h'
    exact ⟨fs, hf, K⟩
  · obtain ⟨fs, hf, _, K⟩ := three j k m hj hk hm h h' h''
    exact ⟨fs, hf, K⟩
  · have a₃ := Nat.lt_trans h'' h₃
    have a₂ := Nat.lt_trans h' a₃
    obtain ⟨_, hf, _⟩ := Plan.grow S (inw (by simpa using And.intro hj (And.intro hk (And.intro hm hl))))
      (all_above (all_above (all_above (all_range ok.four (Nat.lt_trans h a₂)) a₂ h) a₃ h') h₃ h'')
      (three j k m hj hk hm h h' a₃) (ne_of (okThree h h' a₃)) (near l hl h₃)
    cases hf

end

/-! ## The result -/

/-- With the faces `fs` out of `l` there is no table without `w`. -/
def Refuted (ts : List (Tree Word)) (n : Nat) (l : List (List Face)) (w : Word) : Prop :=
  ∀ ws : List Word, Surplus ws w (Upto n) → w.Nodup → (∀ x ∈ w, x ∈ Upto n) → ∀ fs ∈ l, ¬ Known ts ws fs

theorem refuted {ts : List (Tree Word)} {n : Nat} {l : List (List Face)} {w : Word} (c : Book × List Case)
    (h : (c.1.ok n w w && allOk ts n w w c.1 l c.2) = true) : Refuted ts n l w := fun _ S hw ho _ hf =>
  allOk_sound S (and_iff.mp h).1 hw ho (and_iff.mp h).2 hf

theorem refuted_nil {ts : List (Tree Word)} {n : Nat} {w : Word} : Refuted ts n [] w := fun _ _ _ _ _ hf => nomatch hf

/-- The words with the letters `j`, `k` and `m`. -/
def orders₃ (j k m : Nat) : List Word := [[j, k, m], [j, m, k], [k, j, m], [k, m, j], [m, j, k], [m, k, j]]

theorem mem_orders₃ {x y z j k m : Nat} (h : [x, y, z].Nodup) (hx : x ∈ [j, k, m]) (hy : y ∈ [j, k, m])
    (hz : z ∈ [j, k, m]) : [x, y, z] ∈ orders₃ j k m := by
  have nxy : x ≠ y := fun e => (List.nodup_cons.mp h).1 (e ▸ List.mem_cons_self)
  have nxz : x ≠ z := fun e => (List.nodup_cons.mp h).1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have nyz : y ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp h).2).1 (e ▸ List.mem_cons_self)
  have mem {a : Nat} (h : a ∈ [j, k, m]) : a = j ∨ a = k ∨ a = m :=
    (List.mem_cons.mp h).imp id fun h => (List.mem_cons.mp h).imp id List.mem_singleton.mp
  unfold orders₃
  rcases mem hx with rfl | rfl | rfl <;> rcases mem hy with rfl | rfl | rfl <;> rcases mem hz with rfl | rfl | rfl <;>
    first
    | exact (nxy rfl).elim
    | exact (nxz rfl).elim
    | exact (nyz rfl).elim
    | exact .head _
    | exact .tail _ (.head _)
    | exact .tail _ (.tail _ (.head _))
    | exact .tail _ (.tail _ (.tail _ (.head _)))
    | exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    | exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

/-- All checks of the certificates. The absent word begins with `n`. -/
structure Plan.Cases (ts : List (Tree Word)) (n : Nat) (p : Plan) : Prop where
  up : ∀ j k, j < k → k < n → Refuted ts n (p.two' j k) [n, j, k]
  down : ∀ j k, j < k → k < n → Refuted ts n (p.two' j k) [n, k, j]
  three : ∀ j k m, j < k → k < m → m < n → ∀ v ∈ orders₃ j k m, Refuted ts n (p.three' j k m) (n :: v)

/-- A word and its certificate. -/
abbrev Certs := List (Word × Book × List Case)

/-- The list `l` is empty, or the word is one of `apart`, or there is a certificate for it. -/
def caseOk (ts : List (Tree Word)) (n : Nat) (apart : List Word) (cs : Certs) (l : List (List Face)) (v : Word) : Bool :=
  match l with
  | [] => true
  | _ :: _ => apart.any (same v) || cs.any fun c => same c.1 v &&
      (c.2.1.ok n (n :: v) (n :: v) && allOk ts n (n :: v) (n :: v) c.2.1 l c.2.2)

theorem case_sound {ts : List (Tree Word)} {n : Nat} {apart : List Word} {cs : Certs} {l : List (List Face)} {v : Word}
    (hg : v ∈ apart → Refuted ts n l (n :: v)) (h : caseOk ts n apart cs l v = true) : Refuted ts n l (n :: v) := by
  match l, hg, h with
  | [], _, _ => exact refuted_nil
  | f :: l, hg, h =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨u, hu, e⟩ := List.any_eq_true.mp h
      exact hg (same_iff.mp e ▸ hu)
    · obtain ⟨c, _, e⟩ := List.any_eq_true.mp h
      exact refuted c.2 (and_iff.mp e).2

def Plan.casesOk (ts : List (Tree Word)) (n : Nat) (p : Plan) (apart : List Word) (cs : Certs) : Bool :=
  (List.range n).all fun j => (above n j).all fun k =>
    caseOk ts n apart cs (p.two' j k) [j, k] && caseOk ts n apart cs (p.two' j k) [k, j] &&
      (above n k).all fun m => (orders₃ j k m).all (caseOk ts n apart cs (p.three' j k m))

theorem Plan.cases {ts : List (Tree Word)} {n : Nat} {p : Plan} {apart : List Word} (cs : Certs)
    (h : p.casesOk ts n apart cs = true)
    (hg : ∀ j k, j < k → k < n → ([j, k] ∈ apart → Refuted ts n (p.two' j k) [n, j, k]) ∧
      ([k, j] ∈ apart → Refuted ts n (p.two' j k) [n, k, j]))
    (hl : ∀ v ∈ apart, v.length = 2) : p.Cases ts n := by
  have two {j k} (a : j < k) (b : k < n) := and_iff.mp (all_above (all_range h (Nat.lt_trans a b)) b a)
  refine ⟨fun j k a b => ?_, fun j k a b => ?_, fun j k m a b c v hv => ?_⟩
  · exact case_sound (hg j k a b).1 (and_iff.mp (two a b).1).1
  · exact case_sound (hg j k a b).2 (and_iff.mp (two a b).1).2
  · refine case_sound (fun hv' => ?_) (List.all_eq_true.mp (all_above (two a (Nat.lt_trans b c)).2 c b) v hv)
    have : v.length = 3 := by
      unfold orders₃ at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact absurd ((hl v hv').symm.trans this) (by decide)

/-- **No table lacks a word that isn't empty**, for the letters up to `n`. -/
theorem absent_empty {ts : List (Tree Word)} {n : Nat} {p : Plan} (C : Complete ts n) (ok : p.Ok ts n) (c : p.Cases ts n)
    {ws : List Word} {w : Word} (S : Surplus ws w (Upto n)) (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ Upto n) : w = [] := by
  match w, S, hw, ho with
  | [], _, _, _ => rfl
  | g :: w, S, hw, ho =>
    exfalso
    have l₃ := S.three hw ho nofun
    obtain ⟨f, ws', hf, S', R, hfn, hg⟩ := normal_form S (upto.mp (ho g List.mem_cons_self))
    have hv : (n :: w.map f).Nodup := hg ▸ nodup_map (l := g :: w) hw fun x _ y _ => hf x y
    have hov : ∀ x ∈ n :: w.map f, x ∈ Upto n := fun x hx => by
      have hx : x ∈ (g :: w).map f := by rw [List.map_cons, hg]; exact hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact upto.mpr (hfn y (upto.mp (ho y hy)))
    have hl : 2 ≤ (w.map f).length := by rw [List.length_map]; exact Nat.le_of_succ_le_succ l₃
    generalize w.map f = v at S' hv hov hl
    obtain ⟨P₂, P₃, P₄⟩ := Plan.covers ok C S' R
    have hn : ∀ x ∈ v, x < n := fun x hx => Nat.lt_of_le_of_ne (upto.mp (hov x (List.mem_cons_of_mem _ hx)))
      fun e => (List.nodup_cons.mp hv).1 (e ▸ hx)
    have dv := (List.nodup_cons.mp hv).2
    -- the letters in their order
    have hm : ∀ x, x ∈ (List.range n).filter (fun x => decide (x ∈ v)) ↔ x ∈ v := fun x => by
      rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
      exact ⟨And.right, fun h => ⟨hn x h, h⟩⟩
    have hp : ((List.range n).filter fun x => decide (x ∈ v)).Pairwise (· < ·) :=
        (range_lt n).sublist List.filter_sublist
    have hl' : ((List.range n).filter fun x => decide (x ∈ v)).length = v.length :=
      (perm_of ((range_nodup n).sublist List.filter_sublist) dv hm).length_eq
    generalize (List.range n).filter (fun x => decide (x ∈ v)) = l at hm hp hl'
    match v, l, hl, hl' with
    | [x, y], _, _, _ =>
      have hx := hn x List.mem_cons_self
      have hy := hn y (List.mem_cons_of_mem _ List.mem_cons_self)
      have mx : x ∈ [x, y] := List.mem_cons_self
      have my : y ∈ [x, y] := List.mem_cons_of_mem _ List.mem_cons_self
      rcases Nat.lt_or_gt_of_ne fun e : x = y => (List.nodup_cons.mp dv).1 (e ▸ List.mem_cons_self) with h | h
      · obtain ⟨fs, hf, K⟩ := P₂ x y mx my h hy
        exact c.up x y h hy ws' S' hv hov fs hf K
      · obtain ⟨fs, hf, K⟩ := P₂ y x my mx h hx
        exact c.down y x h hx ws' S' hv hov fs hf K
    | [x, y, z], [j, k, m], _, _ =>
      obtain ⟨a, b⟩ := List.pairwise_cons.mp hp
      have h₁ := a k List.mem_cons_self
      have h₂ := (List.pairwise_cons.mp b).1 m List.mem_cons_self
      have mj := (hm j).mp List.mem_cons_self
      have mk := (hm k).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      have mm := (hm m).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨fs, hf, K⟩ := P₃ j k m mj mk mm h₁ h₂ (hn m mm)
      exact c.three j k m h₁ h₂ (hn m mm) _ (mem_orders₃ dv ((hm x).mpr List.mem_cons_self)
        ((hm y).mpr (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hm z).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ws' S' hv hov fs hf K
    | _ :: _ :: _ :: _ :: _, j :: k :: m :: o :: _, _, _ =>
      obtain ⟨a, b⟩ := List.pairwise_cons.mp hp
      obtain ⟨b, d⟩ := List.pairwise_cons.mp b
      have h₃ := (List.pairwise_cons.mp d).1 o List.mem_cons_self
      have mo := (hm o).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      exact P₄ j k m o ((hm j).mp List.mem_cons_self) ((hm k).mp (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hm m).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) mo
        (a k List.mem_cons_self) (b m List.mem_cons_self) h₃ (hn o mo)

/-! ## Any names of the fields -/

section
variable {α : Type} [DecidableEq α]

/-- The place of a field in a list. -/
def pos (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else pos x ys + 1

theorem pos_inj {x y : α} : ∀ {l : List α}, x ∈ l → y ∈ l → pos x l = pos y l → x = y
  | z :: l, hx, hy, e => by
    unfold pos at e
    by_cases h : x = z
    · by_cases h' : y = z
      · exact h.trans h'.symm
      · rw [ite_eq_left h, ite_eq_right h'] at e; cases e
    · by_cases h' : y = z
      · rw [ite_eq_right h, ite_eq_left h'] at e; cases e
      · rw [ite_eq_right h, ite_eq_right h'] at e
        exact pos_inj ((List.mem_cons.mp hx).resolve_left h) ((List.mem_cons.mp hy).resolve_left h') (Nat.succ.inj e)

theorem pos_list : ∀ {l : List α} {s : Nat}, l.Nodup → l.map (fun x => s + pos x l) = List.range' s l.length
  | [], _, _ => rfl
  | y :: l, s, h => by
    obtain ⟨hy, h⟩ := List.nodup_cons.mp h
    have e₁ : s + pos y (y :: l) = s := by unfold pos; rw [ite_eq_left rfl]; rfl
    have e₂ : ∀ x ∈ l, s + pos x (y :: l) = s + 1 + pos x l := fun x hx => by
      show s + (if x = y then 0 else pos x l + 1) = _
      rw [ite_eq_right fun e : x = y => hy (e ▸ hx), Nat.add_right_comm, Nat.add_assoc]
    rw [List.map_cons, e₁, List.map_congr_left e₂, pos_list h]
    rfl

/-- **No table lacks a tail that isn't empty**: for any `n + 1` fields. -/
theorem absent_nil {ts : List (Tree Word)} {n : Nat} {p : Plan} (C : Complete ts n) (ok : p.Ok ts n) (c : p.Cases ts n)
    {xs : List α} (hx : xs.Nodup) (hl : xs.length = n + 1) (all : ∀ x, x ∈ xs) {ws : List (List α)} {w : List α}
    (hw : w.Nodup) (S : Surplus ws w xs) : w = [] := by
  have hf : ∀ x y, pos x xs = pos y xs → x = y := fun x y => pos_inj (all x) (all y)
  have e : xs.map (fun x => pos x xs) = Upto n := by
    have := pos_list (s := 0) hx
    rw [hl, ← List.range_eq_range'] at this
    exact (List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans this
  have S' := S.map hf
  rw [e] at S'
  refine List.map_eq_nil_iff.mp (absent_empty C ok c S' (nodup_map hw fun x _ y _ => hf x y) fun x hx => ?_)
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact e ▸ List.mem_map_of_mem (all y)

end

end Cleap.Trace.Obs.FieldsEnv.Absent
