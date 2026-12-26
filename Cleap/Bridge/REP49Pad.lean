import Cleap.Bridge.REP42Uses

/-!
# Cleap.Bridge.REP49Pad: an environment with unused numbers (step REP49)

doc/TASK-LEAN-AFTER-726.md; doc/DESIGN.md D24, D33, Q22. The choices of a program are numbered by its text. So two
programs with different environments number the same client in two ways, and can't be compared number by number.

* `pad d j`: the environment `d`, beside a program `j` that is never run. It has the numbers of both.
* **`pad_agree`**: no client tells `pad d j` from `d`. So two environments may be taken to use equally many numbers.
-/

namespace Cleap.Trace.Obs.Uses

open KicsLean

/-! ## Maps under other names -/

section Renaming

/-- The two maps have the same decisions, in the same sequence, about choices that `J` relates. -/
def Renaming (J : ID → ID → Prop) (D E : DecisionMap) : Prop := ∃ l : List ((ID × ID) × Bool),
  (∀ x ∈ l, J x.1.1 x.1.2) ∧ D = l.map (fun x => (x.1.1, dec x.2)) ∧ E = l.map (fun x => (x.1.2, dec x.2))

variable {J : ID → ID → Prop} (inj : ∀ {i j i' j'}, J i j → J i' j' → (i = i' ↔ j = j'))
include inj

theorem Renaming.look {i j : ID} (h : J i j) : ∀ l : List ((ID × ID) × Bool), (∀ x ∈ l, J x.1.1 x.1.2) →
    (l.map fun x => (x.1.1, dec x.2) : DecisionMap).lookup i = (l.map fun x => (x.1.2, dec x.2) : DecisionMap).lookup j
  | [], _ => rfl
  | ((i', j'), k) :: l, hl => by
    have hi := inj h (hl _ List.mem_cons_self)
    have ih := Renaming.look h l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases e : i = i'
    · cases e
      cases hi.mp rfl
      exact (Grows.lookup_cons_self ..).trans (Grows.lookup_cons_self ..).symm
    · exact (Grows.lookup_cons_ne e _ _).trans (ih.trans (Grows.lookup_cons_ne (fun e' => e (hi.mpr e')) _ _).symm)

/-- Names that correspond one to one can be read for each other. -/
theorem twin_renaming {N : ID → ID → Prop} (hN : ∀ {i j}, J i j → N i j) {i j : ID} (h : J i j) :
    Twin N (Renaming J) i j := by
  refine ⟨hN h, ?_, ?_, ?_⟩
  · rintro _ _ ⟨l, hl, rfl, rfl⟩
    exact Renaming.look inj h l hl
  · rintro _ _ _ ⟨l, hl, rfl, rfl⟩ hd
    refine two_look (fun x hx => ?_) hd
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨y.2, rfl⟩
  · rintro _ _ ⟨l, hl, rfl, rfl⟩ _ k
    refine ⟨((i, j), k) :: l, fun x hx => ?_, rfl, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    · exact hl x hx

omit inj in
/-- With the same places they show the same. -/
theorem Renaming.log {P P' : ID → Option Nat} (hP : ∀ {i j}, J i j → P i = P' j) {D E : DecisionMap}
    (h : Renaming J D E) : D.map (decisionView P) = E.map (decisionView P') := by
  obtain ⟨l, hl, rfl, rfl⟩ := h
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  show (P x.1.1, _) = (P' x.1.2, _)
  rw [hP (hl x hx)]

end Renaming

/-! ## Unused numbers -/

section Pad

variable {a b c : Ty}

/-- **The environment `d` with the numbers of `j` as well.** Nothing asks for `j`. -/
def pad (d : Tm [] c) (j : Tm [] a) : Tm [] c := .fst (.pair d j)

theorem pad_sites (d : Tm [] c) (j : Tm [] a) : (pad d j).sites = d.sites + j.sites := rfl

/-- The choice `i` of a program with `d` is the choice `i'` of the program with `pad d j`. -/
def Padded (d : Tm [] c) (j : Tm [] a) (i i' : ID) : Prop :=
  (∃ (q : List Nat) (k : Nat), k < d.sites ∧ i = .prog (q ++ (0 + k) :: []) ∧ i' = i) ∨
  ∃ (q : List Nat) (k : Nat), i = .prog (q ++ (0 + d.sites + k) :: []) ∧
    i' = .prog (q ++ (0 + (pad d j).sites + k) :: [])

theorem Padded.inj {d : Tm [] c} {j : Tm [] a} {i i' l l' : ID} (h : Padded d j i i') (h' : Padded d j l l') :
    i = l ↔ i' = l' := by
  have hs := pad_sites d j
  rcases h with ⟨q, k, hk, rfl, rfl⟩ | ⟨q, k, rfl, rfl⟩ <;> rcases h' with ⟨q', k', hk', rfl, rfl⟩ | ⟨q', k', rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun h => by have := (prog_inj h).2; omega, fun h => by have := (prog_inj h).2; omega⟩
  · exact ⟨fun h => by have := (prog_inj h).2; omega, fun h => by have := (prog_inj h).2; omega⟩
  · constructor <;> intro h <;> obtain ⟨rfl, h₂⟩ := prog_inj h <;> rw [Nat.add_left_cancel h₂]

/-- The place of a choice, by the number at the root. -/
theorem placeOf_eq (t : Tm [] b) (q : List Nat) (k : Nat) :
    placeOf t (.prog (q ++ k :: [])) = t.place .nil 0 k q.reverse := by
  show (match (q ++ [k]).reverse with
    | [] => none
    | k :: rest => t.place .nil 0 k rest) = _
  rw [List.reverse_append]
  rfl

/-- The places of a client after its environment don't depend on how many numbers that has. -/
theorem client_place (d : Tm [] c) (u : Tm [.shared c] b) (k : Nat) (rest : List Nat) :
    (Tm.letS d u).place .nil 0 (0 + d.sites + k) rest = u.place (.cons (b := .shared c) () .nil) 0 (0 + k) rest := by
  refine (place_body _ _ _ rest (Nat.not_lt.mpr (Nat.le_add_right ..))).trans ?_
  have h := place_add u (.cons (b := .shared c) () .nil) 0 (0 + k) rest d.sites
  rw [Nat.add_right_comm] at h
  exact h

theorem Padded.place {d : Tm [] c} {j : Tm [] a} (u : Tm [.shared c] b) {i i' : ID} (h : Padded d j i i') :
    placeOf (.letS d u) i = placeOf (.letS (pad d j) u) i' := by
  rcases h with ⟨q, k, hk, rfl, rfl⟩ | ⟨q, k, rfl, rfl⟩
  · rw [placeOf_eq, placeOf_eq]
    have h₁ : 0 + k < 0 + d.sites := Nat.add_lt_add_left hk 0
    have h₂ : 0 + k < 0 + (pad d j).sites := Nat.lt_of_lt_of_le h₁ (Nat.add_le_add_left (Nat.le_add_right ..) 0)
    refine (place_bound _ _ _ _ h₁).trans (Eq.trans ?_ (place_bound _ _ _ _ h₂).symm)
    exact (ite_eq_left h₁).symm
  · rw [placeOf_eq, placeOf_eq, client_place, client_place]

/-- **No client tells the padded environment from the environment.** -/
theorem pad_agree (d : Tm [] c) (j : Tm [] a) (u : Tm [.shared c] b) : Agree (.letS d u) (.letS (pad d j) u) := by
  intro ks
  refine (outcome_iff (run_log _ 0 ks) (run_log _ 0 ks)).mpr ?_
  let N : ID → ID → Prop := fun i i' => placeOf (.letS d u) i = placeOf (.letS (pad d j) u) i'
  have hJ : ∀ {i i'}, Padded d j i i' → Twin N (Renaming (Padded d j)) i i' :=
    twin_renaming (fun h h' => h.inj h') fun h => h.place u
  have env : SimVal N (Renaming (Padded d j)) c (copy d 0 []) (copy (pad d j) 0 []) := by
    have e : copy (pad d j) 0 [] = copy d 0 [] := fst_mk 0 (copy d 0 []) (tr kics 0 j .nil [] (0 + d.sites))
    rw [e]
    exact tr_two hJ 0 d (fun q k hk => .inl ⟨q, k, hk, rfl, rfl⟩) .nil
  exact ((tr_two hJ 0 u (fun q k _ => .inr ⟨q, k, rfl, rfl⟩) (.shared env .nil)).whole
    ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩ ks).imp fun _ _ _ _ ⟨hv, h⟩ => ⟨hv, h.log fun h => h.place u⟩

end Pad

end Cleap.Trace.Obs.Uses
