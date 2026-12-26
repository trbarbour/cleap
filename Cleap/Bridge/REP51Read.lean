import Cleap.Bridge.REP51Paths

/-!
# Cleap.Bridge.REP51Read: a path and its pattern have the same completions (step REP51)

doc/TASK-LEAN-AFTER-726.md, "REP51"; doc/DESIGN.md D24, Q22. The definitions are in `Cleap.Bridge.REP51Paths`.

* **`sat_iff`**: an assignment satisfies a path exactly if its values agree with the pattern that is read off the path.
* `uses_all`: each unread place occurs in the pattern.
* **`region_eq`**: so the number of assignments that satisfy the path, the count of the pattern in step REP41 and the product
  over the unread places are the same number.
* `pattern_total`: a well-scoped path has a pattern. The rank that `WellScoped` gives bounds the fuel.
-/

namespace Cleap.REP51

open KicsLean
open Cleap.REP41 (Ty Val Var Env Pat Names)
open Cleap.REP37 (Assign set val bitT)

variable {W : World} {D : DecisionMap} {L : List (ID × Ty .type)}

/-! ## The step from an ID to one below it -/

/-- An argument has a type only below a constructor that has it. -/
theorem typeAt_arg {q : Nat} {i : ID} {t : Ty .type} (h : typeAt W D (.arg q i) = some t) :
    ∃ cs k a fs, typeAt W D i = some (.data cs) ∧ D.lookup i = some (.ctor k a) ∧ altAt cs k = some fs ∧
        fieldAt fs q = some t := by
  simp only [typeAt] at h
  split at h
  · next t' k a h₁ h₂ =>
    obtain ⟨fs, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h
    cases t' with
    | data cs => exact ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩
  · cases h

theorem typeAt_field {q k a : Nat} {i : ID} {t : Ty .type} {cs : Ty .alts} {fs : Ty .fields} (h₁ : typeAt W D i = some (.data cs))
    (h₂ : D.lookup i = some (.ctor k a)) (h₃ : altAt cs k = some fs) (h₄ : fieldAt fs q = some t) :
    typeAt W D (.arg q i) = some t := by
  simp only [typeAt, h₁, h₂]
  show (altAt cs k).bind _ = _
  rw [h₃]; exact h₄

theorem linked_ctor (hl : Linked W D) {i : ID} {cs : Ty .alts} {k a : Nat} (h : typeAt W D i = some (.data cs))
    (hd : D.lookup i = some (.ctor k a)) : (altAt cs k).map (len (k := .fields)) = some a := by
  have := hl _ (DecisionMap.lookup_mem hd)
  simp only [fitsB, h] at this
  exact of_decide_eq_true this

theorem linked_alias (hl : Linked W D) {i j : ID} {t : Ty .type} (h : typeAt W D i = some t)
    (hd : D.lookup i = some (.alias j)) : typeAt W D j = some t := by
  have := hl _ (DecisionMap.lookup_mem hd)
  simp only [fitsB, h] at this
  exact of_decide_eq_true this

/-- An ID with a type is in the path's scope. -/
theorem scoped_of_type (hl : Linked W D) : ∀ {i : ID} {t : Ty .type}, typeAt W D i = some t → D.ScopedIn i
  | .prog _, _, _ => trivial
  | .arg _ _, _, h => by
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    have ha := linked_ctor hl h₁ h₂
    rw [h₃] at ha
    exact ⟨scoped_of_type hl h₁, k, a, DecisionMap.lookup_mem h₂, Option.some.inj ha ▸ field_lt h₄⟩

/-- **A linked path is well-scoped** if each ID has one entry and there is a rank. -/
theorem wellScoped_of_linked (hl : Linked W D) (hD : (D.map Prod.fst).Nodup) {r : ID → Nat}
    (h₁ : ∀ i j, (i, Decision.alias j) ∈ D → r j < r i)
    (h₂ : ∀ i k a, (i, Decision.ctor k a) ∈ D → ∀ t, t < a → r (.arg t i) < r i) : D.WellScoped := by
  have key : ∀ e ∈ D, ∃ t, typeAt W D e.1 = some t := fun e he => by
    have h := hl e he
    cases ht : typeAt W D e.1 with
    | none => simp only [fitsB, ht] at h; cases h
    | some t => exact ⟨t, rfl⟩
  refine ⟨hD, fun e he => (key e he).elim fun _ h => scoped_of_type hl h, fun i j he => ?_, r, h₁, h₂⟩
  obtain ⟨t, h⟩ := key _ he
  exact scoped_of_type hl (linked_alias hl h (DecisionMap.lookup_of_mem hD he))

/-! ## What reading gives -/

section ReadIn

variable {Γ : List (Ty .type)} {r : ID → (t : Ty .type) → Option (Pat Γ t)}

theorem readIn_fields : ∀ {fs : Ty .fields} {i : ID} {q₀ : Nat} {P : Pat Γ fs}, readIn r fs (i, q₀) = some P →
    ∀ {q : Nat} {t : Ty .type}, fieldAt fs q = some t → ∃ p, r (.arg (q₀ + q) i) t = some p ∧
      (∀ e, nth (code (P.inst e) : List GTerm) q = some (code (p.inst e))) ∧ ∀ n, p.uses n = true → P.uses n = true
  | .nil, _, _, _, _, _, _, h => nomatch h
  | .field t fs, i, q₀, P, h, q, t', h' => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨P', hP, rfl⟩ := Option.map_eq_some_iff.mp h
    cases q with
    | zero => cases h'; exact ⟨p, hp, fun _ => rfl, fun n h => (Bool.or_eq_true _ _).mpr (.inl h)⟩
    | succ q =>
      obtain ⟨p', h₁, h₂, h₃⟩ := readIn_fields hP (q := q) h'
      refine ⟨p', ?_, h₂, fun n h => (Bool.or_eq_true _ _).mpr (.inr (h₃ n h))⟩
      rw [Nat.add_comm q 1, ← Nat.add_assoc]; exact h₁

theorem readIn_alts : ∀ {cs : Ty .alts} {i : ID} {k : Nat} {P : Pat Γ cs}, readIn r cs (i, k) = some P →
    ∃ fs, altAt cs k = some fs ∧ (∀ e, (code (P.inst e)).1 = k ∧ (code (P.inst e)).2.length = len fs) ∧
      ∀ {q : Nat} {t : Ty .type}, fieldAt fs q = some t → ∃ p, r (.arg q i) t = some p ∧
        (∀ e, nth (code (P.inst e)).2 q = some (code (p.inst e))) ∧ ∀ n, p.uses n = true → P.uses n = true
  | .none, _, _, _, h => nomatch h
  | .alt fs cs, i, 0, P, h => by
    obtain ⟨P', hP, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fs, rfl, fun e => ⟨rfl, code_length (P'.inst e)⟩, fun {q t} h' => ?_⟩
    obtain ⟨p, h₁, h₂⟩ := readIn_fields hP h'
    exact ⟨p, by rw [Nat.zero_add] at h₁; exact h₁, h₂⟩
  | .alt fs cs, i, k + 1, P, h => by
    obtain ⟨P', hP, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨fs', h₁, h₂, h₃⟩ := readIn_alts hP
    exact ⟨fs', h₁, fun e => ⟨congrArg (· + 1) (h₂ e).1, (h₂ e).2⟩, h₃⟩

/-- Reading the fields works if each field can be read. -/
theorem readIn_fields_some : ∀ {fs : Ty .fields} {i : ID} {q₀ : Nat},
    (∀ q t, fieldAt fs q = some t → ∃ p, r (.arg (q₀ + q) i) t = some p) → ∃ P, readIn r fs (i, q₀) = some P
  | .nil, _, _, _ => ⟨_, rfl⟩
  | .field t fs, i, q₀, h => by
    obtain ⟨p, hp⟩ := h 0 t rfl
    obtain ⟨P, hP⟩ := readIn_fields_some (fs := fs) (i := i) (q₀ := q₀ + 1) fun q t' h' => by
      rw [Nat.add_assoc, Nat.add_comm 1 q]; exact h (q + 1) t' h'
    refine ⟨.pair p P, ?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨p, hp, congrArg (Option.map _) hP⟩

theorem readIn_alts_some : ∀ {cs : Ty .alts} {i : ID} {k : Nat} {fs : Ty .fields}, altAt cs k = some fs →
    (∀ q t, fieldAt fs q = some t → ∃ p, r (.arg q i) t = some p) → ∃ P, readIn r cs (i, k) = some P
  | .none, _, _, _, h, _ => nomatch h
  | .alt fs _, i, 0, _, h, h' => by
    cases h
    obtain ⟨P, hP⟩ := readIn_fields_some (r := r) (i := i) (q₀ := 0) fun q t h => by rw [Nat.zero_add]; exact h' q t h
    exact ⟨.here P, congrArg (Option.map _) hP⟩
  | .alt _ cs, i, k + 1, _, h, h' => by
    obtain ⟨P, hP⟩ := readIn_alts_some (cs := cs) (i := i) (k := k) h h'
    exact ⟨.there P, congrArg (Option.map _) hP⟩

end ReadIn

/-- One step of reading, for each decision. -/
theorem read_none {i : ID} {cs : Ty .alts} (h : D.lookup i = none) (f : Nat) :
    read D L (f + 1) i (.data cs) = (find L i (.data cs)).map .var := by simp only [read, h]

theorem read_alias {i j : ID} {t : Ty .type} (h : D.lookup i = some (.alias j)) (f : Nat) :
    read D L (f + 1) i t = read D L f j t := by
  cases t with
  | data cs => simp only [read, h]

theorem read_ctor {i : ID} {cs : Ty .alts} {k a : Nat} (h : D.lookup i = some (.ctor k a)) (ha : (altAt cs k).map (len (k :=
    .fields)) = some a)
    (f : Nat) : read D L (f + 1) i (.data cs) = (readIn (read D L f) cs (i, k)).map .con := by
  simp only [read, h, ha, ite_true]

/-- More fuel doesn't change a pattern. -/
theorem read_mono : ∀ {f : Nat} {i : ID} {t : Ty .type} {p : Pat (types L) t}, read D L f i t = some p →
    read D L (f + 1) i t = some p
  | f + 1, i, .data cs, p, h => by
    have key : ∀ {k : REP41.Kind} (t : Ty k) (l : Loc k) (P : Pat (types L) t), readIn (read D L f) t l = some P →
        readIn (read D L (f + 1)) t l = some P := by
      intro k t
      induction t with
      | data cs _ => intro i P h; exact read_mono h
      | none => intro _ _ h; cases h
      | alt fs cs ih₁ ih₂ =>
        rintro ⟨i, k⟩ P h
        cases k with
        | zero =>
          obtain ⟨P', h', rfl⟩ := Option.map_eq_some_iff.mp h
          exact congrArg (Option.map _) (ih₁ _ _ h')
        | succ k =>
          obtain ⟨P', h', rfl⟩ := Option.map_eq_some_iff.mp h
          exact congrArg (Option.map _) (ih₂ _ _ h')
      | nil => intro _ _ h; exact h
      | field t fs _ ih₂ =>
        rintro ⟨i, q⟩ P h
        obtain ⟨p, hp, h₁⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨P', h₂, rfl⟩ := Option.map_eq_some_iff.mp h₁
        exact Option.bind_eq_some_iff.mpr ⟨p, read_mono hp, congrArg (Option.map _) (ih₂ (i, q + 1) _ h₂)⟩
    cases hd : D.lookup i with
    | none => rw [read_none hd] at h ⊢; exact h
    | some d => cases d with
      | alias j => rw [read_alias hd] at h ⊢; exact read_mono h
      | ctor k a =>
        by_cases ha : (altAt cs k).map (len (k := .fields)) = some a
        · rw [read_ctor hd ha] at h ⊢
          obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp h
          exact congrArg (Option.map _) (key _ _ _ hP)
        · simp only [read, hd, ite_eq_right ha] at h; cases h

theorem read_le {f g : Nat} (hfg : f ≤ g) {i : ID} {t : Ty .type} {p : Pat (types L) t} (h : read D L f i t = some p) :
    read D L g i t = some p := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact read_mono ih

theorem read_unique {f g : Nat} {i : ID} {t : Ty .type} {p p' : Pat (types L) t} (h : read D L f i t = some p)
    (h' : read D L g i t = some p') : p = p' :=
  Option.some.inj ((read_le (Nat.le_max_left f g) h).symm.trans (read_le (Nat.le_max_right f g) h'))

/-! ## The unknowns -/

theorem root_mem : ∀ {W : World} {p : Supply} {t : Ty .type}, root W p = some t → (p, t) ∈ W
  | (q, t') :: W, p, t, h => by
    simp only [root] at h
    split at h
    · next e => cases h; exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (root_mem h)

theorem root_of_mem : ∀ {W : World}, (W.map Prod.fst).Nodup → ∀ {p : Supply} {t : Ty .type}, (p, t) ∈ W → root W p = some t
  | (q, t') :: W, hn, p, t, h => by
    have hn := List.nodup_cons.mp hn
    simp only [root]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ite_eq_left rfl
    · have hne : p ≠ q := fun e => hn.1 (List.mem_map.mpr ⟨_, h, e⟩)
      rw [ite_eq_right hne]; exact root_of_mem hn.2 h

theorem assign_root : ∀ {W : World} (v : Val (record W)) {p : Supply} {t : Ty .type}, root W p = some t →
    ∃ w : Val t, assign v p = code w
  | (q, t') :: W, .pair v w, p, t, h => by
    simp only [root] at h
    split at h
    · next e => cases h; subst e; exact ⟨v, REP37.set_same _ _ _⟩
    · next e =>
      obtain ⟨u, hu⟩ := assign_root w h
      exact ⟨u, (REP37.set_other e _ _).trans hu⟩

theorem readAll_root {f : Nat} : ∀ {W : World} {P : Pat (types L) (record W)}, readAll D L f W = some P →
    ∀ {p : Supply} {t : Ty .type}, root W p = some t → ∃ x, read D L f (.prog p) t = some x ∧
      (∀ e, assign (P.inst e) p = code (x.inst e)) ∧ ∀ n, x.uses n = true → P.uses n = true
  | (q, t') :: W, P, h, p, t, hr => by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨P', hP, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [root] at hr
    split at hr
    · next e =>
      cases hr; subst e
      exact ⟨x, hx, fun e => REP37.set_same _ _ _, fun n h => (Bool.or_eq_true _ _).mpr (.inl h)⟩
    · next e =>
      obtain ⟨y, h₁, h₂, h₃⟩ := readAll_root hP hr
      exact ⟨y, h₁, fun e' => (REP37.set_other e _ _).trans (h₂ e'), fun n h => (Bool.or_eq_true _ _).mpr (.inr (h₃ n h))⟩

/-- Two records are the same if they give the same assignment to their unknowns. -/
theorem assign_inj : ∀ {W : World}, (W.map Prod.fst).Nodup → ∀ v w : Val (record W),
    (∀ p t, (p, t) ∈ W → assign v p = assign w p) → v = w
  | [], _, .unit, .unit, _ => rfl
  | (q, t) :: W, hn, .pair v v', .pair w w', h => by
    have hn := List.nodup_cons.mp hn
    have h₀ : code v = code w := by
      have := h q t List.mem_cons_self
      exact (REP37.set_same _ _ _).symm.trans (this.trans (REP37.set_same _ _ _))
    rw [code_inj v w h₀, assign_inj hn.2 v' w' fun p t' hp => ?_]
    have hne : p ≠ q := fun e => hn.1 (List.mem_map.mpr ⟨_, hp, e⟩)
    exact (REP37.set_other hne _ _).symm.trans ((h p t' (List.mem_cons_of_mem _ hp)).trans (REP37.set_other hne _ _))

/-! ## The values below a satisfied path -/

theorem sat_all {σ : Valuation} : satB σ D = true ↔ ∀ e ∈ D, e.2.holds σ e.1 = true := satB_iff σ D

theorem holds_ctor {σ : Valuation} {i : ID} {k a : Nat} (hs : satB σ D = true) (hd : D.lookup i = some (.ctor k a)) :
    ∃ as, σ i = .app k as ∧ as.length = a :=
  Decision.holds_ctor_iff.mp (sat_all.mp hs _ (DecisionMap.lookup_mem hd))

theorem holds_alias {σ : Valuation} {i j : ID} (hs : satB σ D = true) (hd : D.lookup i = some (.alias j)) : σ i = σ j :=
  Decision.holds_alias_iff.mp (sat_all.mp hs _ (DecisionMap.lookup_mem hd))

theorem val_arg {ρ : Assign} {i : ID} {q k : Nat} {as : List GTerm} {g : GTerm} (h : val ρ i = .app k as) (hn : nth as q =
    some g) :
    val ρ (.arg q i) = g := by
  show (nth (val ρ i).args q).getD _ = g
  rw [h]; show (nth as q).getD _ = g; rw [hn]; rfl

/-- **An ID with a type has a value of this type**, if the path holds. -/
theorem typed (v : Val (record W)) (hs : satB (val (assign v)) D = true) : ∀ {i : ID} {t : Ty .type}, typeAt W D i = some t →
    ∃ w : Val t, val (assign v) i = code w
  | .prog p, _, h => assign_root v h
  | .arg q i, t, h => by
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    obtain ⟨w, hw⟩ := typed v hs h₁
    obtain ⟨as, e, _⟩ := holds_ctor hs h₂
    cases w with
    | con w =>
      have e' := GTerm.app.inj (hw.symm.trans e)
      obtain ⟨u, hu⟩ := nth_alt w (e'.1.symm ▸ h₃) h₄
      exact ⟨u, val_arg hw hu⟩

/-! ## Names and unread places -/

theorem find_some : ∀ {L : List (ID × Ty .type)} {i : ID} {t : Ty .type}, (i, t) ∈ L → ∃ x, find L i t = some x
  | (j, t') :: L, i, t, h => by
    simp only [find]
    split
    · exact ⟨_, rfl⟩
    · next hn =>
      rcases List.mem_cons.mp h with h | h
      · cases h; exact (hn ⟨rfl, rfl⟩).elim
      · obtain ⟨x, hx⟩ := find_some h; exact ⟨.s x, congrArg _ hx⟩

/-- A choice of a value for each unread place. -/
theorem env_exists (σ : Valuation) : ∀ {L : List (ID × Ty .type)}, (∀ i t, (i, t) ∈ L → ∃ w : Val t, σ i = code w) →
    ∃ e : Env (types L), ∀ {i : ID} {t : Ty .type} {x : Var (types L) t}, find L i t = some x → σ i = code (e.get x)
  | [], _ => ⟨.nil, fun h => nomatch h⟩
  | (j, t') :: L, h => by
    obtain ⟨w, hw⟩ := h j t' List.mem_cons_self
    obtain ⟨e, he⟩ := env_exists σ (L := L) fun i t hm => h i t (List.mem_cons_of_mem _ hm)
    refine ⟨.cons w e, fun {i t x} hx => ?_⟩
    simp only [find] at hx
    split at hx
    · next hj => obtain ⟨rfl, rfl⟩ := hj; cases hx; exact hw
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx; exact he hy

/-- The unread places have the types that the path gives them. -/
theorem leavesAt_typed : ∀ {k : REP41.Kind} (t : Ty k) (l : Loc k),
    (match k, t, l with
      | .type, t, i => typeAt W D i = some t
      | .alts, cs, (i, n) => ∃ cs₀ k a, typeAt W D i = some (.data cs₀) ∧ D.lookup i = some (.ctor k a) ∧ altAt cs₀ k = altAt cs n
      | .fields, fs, (i, n) => ∀ q t, fieldAt fs q = some t → typeAt W D (.arg (n + q) i) = some t) →
    ∀ e ∈ leavesAt D t l, typeAt W D e.1 = some e.2 ∧ D.lookup e.1 = none
  | _, .data cs, i, h, e, he => by
    simp only [leavesAt] at he
    split at he
    · next hd => cases List.mem_singleton.mp he; exact ⟨h, hd⟩
    · cases he
    · next k a hd => exact leavesAt_typed cs (i, k) ⟨cs, k, a, h, hd, rfl⟩ e he
  | _, .none, _, _, _, he => nomatch he
  | _, .alt fs _, (i, 0), h, e, he => by
    obtain ⟨cs₀, k, a, h₁, h₂, h₃⟩ := h
    exact leavesAt_typed fs (i, 0) (fun q t hq => by rw [Nat.zero_add]; exact typeAt_field h₁ h₂ h₃ hq) e he
  | _, .alt _ cs, (i, _ + 1), h, e, he => leavesAt_typed cs _ h e he
  | _, .nil, _, _, _, he => nomatch he
  | _, .field t fs, (i, n), h, e, he => by
    rcases List.mem_append.mp he with he | he
    · exact leavesAt_typed t (.arg n i) (h 0 t rfl) e he
    · refine leavesAt_typed fs (i, n + 1) (fun q t' hq => ?_) e he
      rw [Nat.add_assoc, Nat.add_comm 1 q]; exact h (q + 1) t' hq

theorem mem_leaves : ∀ {W : World} {e : ID × Ty .type}, e ∈ leaves D W → ∃ p t, (p, t) ∈ W ∧ e ∈ leavesAt D t (.prog p)
  | (p, t) :: W, e, h => by
    rcases List.mem_append.mp h with h | h
    · exact ⟨p, t, List.mem_cons_self, h⟩
    · obtain ⟨p', t', h₁, h₂⟩ := mem_leaves h; exact ⟨p', t', List.mem_cons_of_mem _ h₁, h₂⟩

theorem leaves_of_mem : ∀ {W : World} {p : Supply} {t : Ty .type}, (p, t) ∈ W → ∀ e ∈ leavesAt D t (.prog p), e ∈ leaves D W
  | _ :: _, _, _, h, e, he => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact List.mem_append_left _ he
    · exact List.mem_append_right _ (leaves_of_mem h e he)

theorem leaves_typed (hW : (W.map Prod.fst).Nodup) : ∀ e ∈ leaves D W, typeAt W D e.1 = some e.2 ∧ D.lookup e.1 = none :=
  fun e he => by
    obtain ⟨p, t, hp, he⟩ := mem_leaves he
    exact leavesAt_typed t (.prog p) (root_of_mem hW hp) e he

theorem leavesAt_field : ∀ {fs : Ty .fields} {i : ID} {n q : Nat} {t : Ty .type}, fieldAt fs q = some t →
    ∀ e ∈ leavesAt D t (.arg (n + q) i), e ∈ leavesAt D fs (i, n)
  | .nil, _, _, _, _, h, _, _ => nomatch h
  | .field _ _, _, _, 0, _, h, e, he => by cases h; exact List.mem_append_left _ he
  | .field _ fs, i, n, q + 1, t, h, e, he => by
    refine List.mem_append_right _ (leavesAt_field (fs := fs) h e ?_)
    rw [Nat.add_assoc, Nat.add_comm 1 q]; exact he

theorem leavesAt_alt : ∀ {cs : Ty .alts} {i : ID} {k : Nat} {fs : Ty .fields}, altAt cs k = some fs →
    ∀ e ∈ leavesAt D fs (i, 0), e ∈ leavesAt D cs (i, k)
  | .none, _, _, _, h, _, _ => nomatch h
  | .alt _ _, _, 0, _, h, e, he => by cases h; exact he
  | .alt _ cs, _, _ + 1, _, h, e, he => leavesAt_alt (cs := cs) h e he

/-- **What is unread below an ID is unread on the path.** -/
theorem leaves_below : ∀ {i : ID} {t : Ty .type}, typeAt W D i = some t → ∀ e ∈ leavesAt D t i, e ∈ leaves D W
  | .prog _, _, h, e, he => leaves_of_mem (root_mem h) e he
  | .arg q i, t, h, e, he => by
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    refine leaves_below h₁ e ?_
    simp only [leavesAt, h₂]
    exact leavesAt_alt h₃ e (leavesAt_field (n := 0) h₄ e (by rw [Nat.zero_add]; exact he))

theorem leaf_mem {i : ID} {t : Ty .type} (h : typeAt W D i = some t) (hd : D.lookup i = none) : (i, t) ∈ leaves D W :=
  leaves_below h _ (by cases t; simp only [leavesAt, hd]; exact List.mem_cons_self)

/-! ## A path and its pattern -/

/-- **If the path holds, then the pattern at an ID gives the ID's value**, once the unread places have theirs. -/
theorem read_value (hl : Linked W D) {ρ : Assign} (hs : satB (val ρ) D = true) {e : Env (types L)}
    (he : ∀ {i : ID} {t : Ty .type} {x : Var (types L) t}, find L i t = some x → val ρ i = code (e.get x)) :
    ∀ {f : Nat} {i : ID} {t : Ty .type} {p : Pat (types L) t}, read D L f i t = some p → typeAt W D i = some t →
      val ρ i = code (p.inst e)
  | f + 1, i, .data cs, p, h, ht => by
    cases hd : D.lookup i with
    | none =>
      rw [read_none hd] at h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      exact he hx
    | some d => cases d with
      | alias j =>
        rw [read_alias hd] at h
        exact (holds_alias hs hd).trans (read_value hl hs he h (linked_alias hl ht hd))
      | ctor k a =>
        have ha := linked_ctor hl ht hd
        rw [read_ctor hd ha] at h
        obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨fs, h₁, h₂, h₃⟩ := readIn_alts hP
        obtain ⟨as, hv, hla⟩ := holds_ctor hs hd
        rw [h₁] at ha
        have ha : len fs = a := Option.some.inj ha
        refine hv.trans ?_
        show _ = GTerm.app (code (P.inst e)).1 (code (P.inst e)).2
        rw [(h₂ e).1]
        refine congrArg _ (List.ext_getElem? fun q => ?_)
        rw [← nth_eq, ← nth_eq]
        cases hq : fieldAt fs q with
        | none =>
          have : len fs ≤ q := field_none hq
          rw [nth_eq, nth_eq, List.getElem?_eq_none (hla.trans ha.symm ▸ this), List.getElem?_eq_none ((h₂ e).2.symm ▸ this)]
        | some t =>
          obtain ⟨p, hp, hn, _⟩ := h₃ hq
          have hlt : q < as.length := by rw [hla, ← ha]; exact field_lt hq
          have hg : nth as q = some as[q] := (nth_eq as q).trans (List.getElem?_eq_getElem hlt)
          rw [hn e, hg, ← read_value hl hs he hp (typeAt_field ht hd h₁ hq), val_arg hv hg]

/-- **The pattern at an ID, inside the whole pattern**: it gives the ID's value, and its names occur in the whole. -/
theorem read_inside {f : Nat} {P : Pat (types L) (record W)} (hP : readAll D L f W = some P) (hl : Linked W D) :
    ∀ {i : ID} {t : Ty .type}, typeAt W D i = some t → ∃ g p, read D L g i t = some p ∧
      (∀ e, val (assign (P.inst e)) i = code (p.inst e)) ∧ ∀ n, p.uses n = true → P.uses n = true
  | .prog _, _, h => ⟨f, readAll_root hP h⟩
  | .arg q i, t, h => by
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    obtain ⟨g, p, hp, hv, hu⟩ := read_inside hP hl h₁
    cases g with
    | zero => cases hp
    | succ g =>
      rw [read_ctor h₂ (linked_ctor hl h₁ h₂)] at hp
      obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨fs', h₅, _, h₆⟩ := readIn_alts hQ
      cases h₃.symm.trans h₅
      obtain ⟨p, h₇, h₈, h₉⟩ := h₆ h₄
      exact ⟨g, p, h₇, fun e => val_arg (hv e) (h₈ e), fun n h => hu n (h₉ n h)⟩

/-- **An assignment satisfies a path exactly if its values agree with the pattern.** -/
theorem sat_iff (hW : (W.map Prod.fst).Nodup) (hD : (D.map Prod.fst).Nodup) (hl : Linked W D) {f : Nat}
    {P : Pat (types (leaves D W)) (record W)} (hP : pattern W D f = some P) (v : Val (record W)) :
    satB (val (assign v)) D = true ↔ P.agrees v = true := by
  rw [REP41.agrees_iff]
  constructor
  · intro hs
    obtain ⟨e, he⟩ := env_exists (val (assign v)) fun i t hm => typed v hs (leaves_typed hW _ hm).1
    refine ⟨e, assign_inj hW _ _ fun p t hp => ?_⟩
    have hr := root_of_mem hW hp
    obtain ⟨x, h₁, h₂, _⟩ := readAll_root hP hr
    exact (h₂ e).trans (read_value hl hs he h₁ (i := .prog p) hr).symm
  · rintro ⟨e, rfl⟩
    refine sat_all.mpr fun ⟨i, d⟩ hm => ?_
    have hd := DecisionMap.lookup_of_mem hD hm
    have hfit := hl _ hm
    cases ht : typeAt W D i with
    | none => simp only [fitsB, ht] at hfit; cases hfit
    | some t =>
      obtain ⟨g, p, hp, hv, _⟩ := read_inside hP hl ht
      cases g with
      | zero => cases hp
      | succ g =>
        cases d with
        | alias j =>
          rw [read_alias hd] at hp
          obtain ⟨g', p', hp', hv', _⟩ := read_inside hP hl (linked_alias hl ht hd)
          exact Decision.holds_alias_iff.mpr ((hv e).trans ((read_unique hp hp' ▸ hv' e).symm))
        | ctor k a =>
          cases t with
          | data cs =>
            have ha := linked_ctor hl ht hd
            rw [read_ctor hd ha] at hp
            obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp hp
            obtain ⟨fs, h₁, h₂, _⟩ := readIn_alts hQ
            rw [h₁] at ha
            exact Decision.holds_ctor_iff.mpr ⟨_, (hv e).trans (congrArg (GTerm.app · _) (h₂ e).1),
              (h₂ e).2.trans (Option.some.inj ha)⟩

/-! ## Each unread place is one name -/

/-- `j` is `i` or below it. -/
def Under (i : ID) : ID → Prop
  | .prog p => i = .prog p
  | .arg q j => i = .arg q j ∨ Under i j

def height : ID → Nat
  | .prog _ => 0
  | .arg _ j => height j + 1

theorem under_height {i : ID} : ∀ {j : ID}, Under i j → height i ≤ height j
  | .prog _, h => h ▸ Nat.le_refl _
  | .arg _ _, .inl h => h ▸ Nat.le_refl _
  | .arg _ _, .inr h => Nat.le_succ_of_le (under_height h)

/-- Of two IDs above the same one, one is above the other. -/
theorem under_line {a b : ID} : ∀ {j : ID}, Under a j → Under b j → Under a b ∨ Under b a
  | .prog _, h, h' => .inl (h' ▸ h)
  | .arg _ _, .inl h, h' => .inr (h ▸ h')
  | .arg _ _, h, .inl h' => .inl (h' ▸ h)
  | .arg _ _, .inr h, .inr h' => under_line h h'

theorem under_refl : ∀ i : ID, Under i i
  | .prog _ => rfl
  | .arg _ _ => .inl rfl

theorem under_up {q : Nat} {i : ID} : ∀ {j : ID}, Under (.arg q i) j → Under i j
  | .arg _ _, .inl h => by cases h; exact .inr (under_refl i)
  | .arg _ _, .inr h => .inr (under_up h)

theorem under_fields {q q' : Nat} {i j : ID} (h : Under (.arg q i) j) (h' : Under (.arg q' i) j) : q = q' := by
  have key : ∀ {q q' : Nat}, Under (.arg q i) (.arg q' i) → q = q' := fun h =>
    h.elim (fun e => (ID.arg.inj e).1) fun h => (Nat.not_succ_le_self _ (under_height h)).elim
  exact (under_line h h').elim key fun h => (key h).symm

theorem under_roots {p p' : Supply} : ∀ {j : ID}, Under (.prog p) j → Under (.prog p') j → p = p'
  | .prog _, h, h' => ID.prog.inj (h.trans h'.symm)
  | .arg _ _, .inr h, .inr h' => under_roots h h'

theorem leavesAt_nodup : ∀ {k : REP41.Kind} (t : Ty k) (l : Loc k), ((leavesAt D t l).map Prod.fst).Nodup ∧
    ∀ e ∈ leavesAt D t l, (match k, l with
      | .type, i => Under i e.1
      | .alts, (i, _) => ∃ q, Under (.arg q i) e.1
      | .fields, (i, n) => ∃ q, n ≤ q ∧ Under (.arg q i) e.1)
  | _, .data cs, i => by
    simp only [leavesAt]
    split
    · exact ⟨List.pairwise_singleton _ _, fun e he => by cases List.mem_singleton.mp he; exact under_refl i⟩
    · exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
    · next k _ _ =>
      have := leavesAt_nodup cs (i, k)
      exact ⟨this.1, fun e he => (this.2 e he).elim fun _ h => under_up h⟩
  | _, .none, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | _, .alt fs _, (i, 0) =>
    have := leavesAt_nodup fs (i, 0)
    ⟨this.1, fun e he => (this.2 e he).elim fun q h => ⟨q, h.2⟩⟩
  | _, .alt _ cs, (i, k + 1) => leavesAt_nodup cs (i, k)
  | _, .nil, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | _, .field t fs, (i, n) => by
    have h₁ := leavesAt_nodup t (.arg n i)
    have h₂ := leavesAt_nodup fs (i, n + 1)
    refine ⟨?_, fun e he => (List.mem_append.mp he).elim (fun he => ⟨n, Nat.le_refl n, h₁.2 e he⟩) fun he =>
      (h₂.2 e he).elim fun q h => ⟨q, Nat.le_of_succ_le h.1, h.2⟩⟩
    show ((leavesAt D t (.arg n i) ++ leavesAt D fs (i, n + 1)).map Prod.fst).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨h₁.1, h₂.1, fun a ha b hb e => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨q, hq, hu⟩ := h₂.2 y hy
    cases under_fields (h₁.2 x hx) (e ▸ hu)
    exact Nat.not_succ_le_self _ hq

/-- **No place is listed twice.** -/
theorem leaves_nodup : ∀ {W : World}, (W.map Prod.fst).Nodup → ((leaves D W).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (p, t) :: W, hn => by
    have hn := List.nodup_cons.mp hn
    show ((leavesAt D t (.prog p) ++ leaves D W).map Prod.fst).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨(leavesAt_nodup t (.prog p)).1, leaves_nodup hn.2, fun a ha b hb e => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨p', t', hp, hy⟩ := mem_leaves hy
    refine hn.1 (List.mem_map.mpr ⟨_, hp, ?_⟩)
    exact under_roots ((leavesAt_nodup t' (.prog p')).2 y hy) (e ▸ (leavesAt_nodup t (.prog p)).2 x hx)

/-- A place is its own name. -/
theorem find_idx : ∀ {L : List (ID × Ty .type)}, (L.map Prod.fst).Nodup → ∀ {n : Nat} {i : ID} {t : Ty .type},
    L[n]? = some (i, t) →
    ∃ x, find L i t = some x ∧ x.idx = n
  | (j, t') :: L, _, 0, i, t, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨.z, dite_eq_left ⟨rfl, rfl⟩, rfl⟩
  | (j, t') :: L, hn, n + 1, i, t, h => by
    have hn := List.nodup_cons.mp hn
    obtain ⟨x, hx, hi⟩ := find_idx hn.2 (n := n) h
    simp only [find]
    split
    · next hj => exact (hn.1 (List.mem_map.mpr ⟨_, List.mem_of_getElem? h, hj.1.symm⟩)).elim
    · exact ⟨.s x, congrArg _ hx, congrArg (· + 1) hi⟩

/-- **Every unread place occurs in the pattern.** -/
theorem uses_all (hW : (W.map Prod.fst).Nodup) (hl : Linked W D) {f : Nat} {P : Pat (types (leaves D W)) (record W)}
    (hP : pattern W D f = some P) {n : Nat} (hn : n < (leaves D W).length) : P.uses n = true := by
  obtain ⟨⟨i, t⟩, he⟩ : ∃ e, (leaves D W)[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
  have hm := leaves_typed hW _ (List.mem_of_getElem? he)
  obtain ⟨x, hx, hi⟩ := find_idx (leaves_nodup hW) he
  obtain ⟨g, p, hp, _, hu⟩ := read_inside hP hl hm.1
  cases g with
  | zero => cases hp
  | succ g =>
    cases t with
    | data cs =>
      rw [read_none hm.2, hx] at hp
      cases hp
      exact hu n (by rw [← hi]; exact Nat.beq_refl _)

theorem share_all : ∀ {Γ : List (Ty .type)} {u : Names}, (∀ n, n < Γ.length → u n = true) → REP41.share Γ u = sizes Γ
  | [], _, _ => rfl
  | t :: Γ, u, h => by
    show (if u 0 = true then t.size else 1) * REP41.share Γ u.tail = t.size * sizes Γ
    have : REP41.share Γ u.tail = sizes Γ := share_all fun n hn => h (n + 1) (Nat.succ_lt_succ hn)
    rw [ite_eq_left (h 0 (Nat.succ_pos _)), this]

theorem filled_all : ∀ {Γ : List (Ty .type)} {u : Names}, (∀ n, n < Γ.length → u n = true) → REP41.Filled Γ u
  | [], _, _ => trivial
  | _ :: _, u, h => ⟨fun h' : u 0 = false => (nomatch (h 0 (Nat.succ_pos _)).symm.trans h'),
    filled_all (u := u.tail) fun n hn => h (n + 1) (Nat.succ_lt_succ hn)⟩

/-- **The assignments that satisfy a path**, counted by listing. -/
def region (W : World) (D : DecisionMap) : Nat := (REP41.all (record W)).countP fun v => satB (val (assign v)) D

/-- **Three counts agree**: the assignments that satisfy the path, the values that agree with its pattern, and the product over
its unread places. The types may be empty. -/
theorem region_eq (hW : (W.map Prod.fst).Nodup) (hD : (D.map Prod.fst).Nodup) (hl : Linked W D) {f : Nat}
    {P : Pat (types (leaves D W)) (record W)} (hP : pattern W D f = some P) :
    region W D = (REP41.all (record W)).countP P.agrees ∧
        (REP41.all (record W)).countP P.agrees = REP41.share (types (leaves D W)) P.uses ∧
      REP41.share (types (leaves D W)) P.uses = size W D := by
  have hu : ∀ n, n < (types (leaves D W)).length → P.uses n = true := fun n hn =>
    uses_all hW hl hP (by rw [types, List.length_map] at hn; exact hn)
  refine ⟨?_, REP41.count_pat P (filled_all hu), share_all hu⟩
  exact congrArg (List.countP · _) (funext fun v => Bool.eq_iff_iff.mpr (sat_iff hW hD hl hP v))

/-! ## Every well-scoped path has a pattern -/

theorem read_total (hl : Linked W D) {r : ID → Nat} (h₁ : ∀ i j, (i, Decision.alias j) ∈ D → r j < r i)
    (h₂ : ∀ i k a, (i, Decision.ctor k a) ∈ D → ∀ t, t < a → r (.arg t i) < r i) :
    ∀ {f : Nat} {i : ID} {t : Ty .type}, r i < f → typeAt W D i = some t → ∃ p, read D (leaves D W) f i t = some p
  | f + 1, i, .data cs, hf, ht => by
    cases hd : D.lookup i with
    | none =>
      obtain ⟨x, hx⟩ := find_some (leaf_mem ht hd)
      exact ⟨.var x, by rw [read_none hd, hx]; rfl⟩
    | some d =>
      have hm := DecisionMap.lookup_mem hd
      cases d with
      | alias j =>
        obtain ⟨p, hp⟩ := read_total hl h₁ h₂ (Nat.lt_of_lt_of_le (h₁ i j hm) (Nat.le_of_lt_succ hf)) (linked_alias hl ht hd)
        exact ⟨p, by rw [read_alias hd]; exact hp⟩
      | ctor k a =>
        have ha := linked_ctor hl ht hd
        obtain ⟨fs, hk, hfs⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨P, hP⟩ := readIn_alts_some (r := read D (leaves D W) f) (i := i) hk fun q t hq =>
          read_total hl h₁ h₂ (Nat.lt_of_lt_of_le (h₂ i k a hm q (hfs ▸ field_lt hq)) (Nat.le_of_lt_succ hf))
            (typeAt_field ht hd hk hq)
        exact ⟨.con P, by rw [read_ctor hd ha, hP]; rfl⟩

theorem readAll_some {f : Nat} : ∀ {W : World}, (∀ p t, (p, t) ∈ W → ∃ x, read D L f (.prog p) t = some x) →
    ∃ P, readAll D L f W = some P
  | [], _ => ⟨_, rfl⟩
  | (p, t) :: W, h => by
    obtain ⟨x, hx⟩ := h p t List.mem_cons_self
    obtain ⟨P, hP⟩ := readAll_some fun p t hm => h p t (List.mem_cons_of_mem _ hm)
    exact ⟨.pair x P, Option.bind_eq_some_iff.mpr ⟨x, hx, congrArg (Option.map _) hP⟩⟩

theorem bound (g : Supply → Nat) : ∀ W : World, ∃ F, ∀ p t, (p, t) ∈ W → g p < F
  | [] => ⟨0, fun _ _ h => nomatch h⟩
  | (q, _) :: W => by
    obtain ⟨F, h⟩ := bound g W
    refine ⟨max (g q + 1) F, fun p t hm => ?_⟩
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (h p t hm) (Nat.le_max_right _ _)

/-- **A well-scoped path has a pattern.** Only its rank is needed. -/
theorem pattern_total (hW : (W.map Prod.fst).Nodup) (hD : D.WellScoped) (hl : Linked W D) : ∃ f P, pattern W D f = some P := by
  obtain ⟨r, h₁, h₂⟩ := hD.acyclic
  obtain ⟨F, hF⟩ := bound (fun p => r (.prog p)) W
  exact ⟨F, readAll_some fun p t hm => read_total hl h₁ h₂ (hF p t hm) (root_of_mem hW hm)⟩

/-- **On a well-scoped path the number of satisfying assignments is the product over the unread places.** -/
theorem region_size (hW : (W.map Prod.fst).Nodup) (hD : D.WellScoped) (hl : Linked W D) : region W D = size W D := by
  obtain ⟨f, P, hP⟩ := pattern_total hW hD hl
  obtain ⟨h₁, h₂, h₃⟩ := region_eq hW hD.nodup hl hP
  exact h₁.trans (h₂.trans h₃)

theorem sizes_pos : ∀ {Γ : List (Ty .type)}, (∀ t ∈ Γ, 0 < t.size) → 0 < sizes Γ
  | [], _ => Nat.one_pos
  | _ :: _, h => Nat.mul_pos (h _ List.mem_cons_self) (sizes_pos fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- **Inhabitation**: if each unread place has a type with a value, then some assignment satisfies the path. -/
theorem path_inhabited (hW : (W.map Prod.fst).Nodup) (hD : D.WellScoped) (hl : Linked W D)
    (h : ∀ t ∈ types (leaves D W), 0 < t.size) : ∃ v : Val (record W), satB (val (assign v)) D = true := by
  have hp : 0 < region W D := by rw [region_size hW hD hl]; exact sizes_pos h
  obtain ⟨v, _, hv⟩ := List.countP_pos_iff.mp hp
  exact ⟨v, hv⟩

end Cleap.REP51
