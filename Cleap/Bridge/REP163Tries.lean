import Cleap.Bridge.REP163Weights

/-!
# Cleap.Bridge.REP163Tries: the loads of all tails, computed in one walk (step REP163)

doc/TASK-LEAN-AFTER-1379.md; doc/DESIGN.md D24, D33, Q22. The weights of the demands are in a *trie*: from the start one goes to the field
`m`, and then along the tail `u`. The weight of the demand of `m` and `u` is there.

The load of a tail needs seven places in the trie, one for each field `m`. If the tail gets one more field `x` at its end, each place goes
on to `x`, except that of `x` itself. So **`bounded`** walks through all tails and keeps the seven places. It never looks up a demand
from the start.

* `weight`: the weight in a trie. `Weights.load (weight N)` is then the load of a tail.
* **`bounded_sound`**: if the walk ends well, no tail of different fields has a load of more than `D`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Weights

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-- The places that come next, each with its field, its weight, and the places after it. -/
inductive Trie where
  /-- None. -/
  | nil : Trie
  /-- One more. -/
  | cons (x weight : Nat) (after next : Trie) : Trie

/-- A place: its weight, and what comes after it. -/
structure Place where
  /-- The weight. -/
  weight : Nat
  /-- The places after it. -/
  after : Trie

/-- Goes on to the field `x`. A place that isn't in the trie has the weight 0. -/
noncomputable def step (N : Place) (x : Nat) : Place :=
  Trie.rec ⟨0, .nil⟩ (fun y v after _ _ r => when% (Nat.beq y x) ⟨v, after⟩ r) N.after

/-- Goes on along a tail. -/
noncomputable def follow (N : Place) (u : List Nat) : Place := List.rec (motive := fun _ => Place → Place) (fun N => N)
  (fun x _ next N => next (step N x)) u N

/-- The weight of a demand. -/
noncomputable def weight (N : Place) (m : Nat) (u : List Nat) : Nat := (follow (step N m) u).weight

/-- The places for one more field at the end. -/
noncomputable def more (x : Nat) (st : List (Nat × Place)) : List (Nat × Place) :=
  List.rec [] (fun p _ r => (when% (Nat.beq p.1 x) p (p.1, step p.2 x)) :: r) st

/-- The rest of a list for each of its elements. -/
noncomputable def each (f : Nat → List Nat → Bool) (l : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true)
    (fun x l next seen => when% (f x (List.rec l (fun y _ r => y :: r) seen)) (next (x :: seen)) false) l

/-- **The walk**: whether no tail that goes on with at most `n` of the fields `l` has a load of more than `D`. -/
noncomputable def bounded (D n : Nat) : List Nat → List (Nat × Place) → Bool :=
  Nat.rec (motive := fun _ => List Nat → List (Nat × Place) → Bool) (fun _ st => Nat.ble (sum (fun p => p.2.weight) st) D)
    (fun _ next l st => when% (Nat.ble (sum (fun p => p.2.weight) st) D) (each (fun x l => next l (more x st)) l []) false) n

/-! ## What they say -/

theorem follow_snoc {x : Nat} : ∀ {u : List Nat} {N : Place}, follow N (u ++ [x]) = step (follow N u) x
  | [], _ => rfl
  | _ :: u, _ => follow_snoc (u := u)

theorem when_true {b : Bool} {e : Bool} (h : (when% b e false : Bool) = true) : b = true ∧ e = true := by
  cases b with
  | true => exact ⟨rfl, h⟩
  | false => cases h

/-- The places for the tail `w`. -/
noncomputable def places (N : Place) (xs w : List Nat) : List (Nat × Place) := xs.map fun m => (m, follow (step N m) (without m w))

theorem places_load {N : Place} {xs w : List Nat} : sum (fun p => p.2.weight) (places N xs w) = load (weight N) xs w := sum_map

theorem more_places {N : Place} {w : List Nat} {x : Nat} (hw : x ∉ w) : ∀ {xs : List Nat},
    more x (places N xs w) = places N xs (w ++ [x])
  | [] => rfl
  | m :: xs => by
    refine (List.cons_eq_cons.mpr ⟨?_, more_places hw⟩ :
      (_ :: more x (places N xs w) : List (Nat × Place)) = _ :: places N xs (w ++ [x]))
    show (when% (Nat.beq m x) (m, follow (step N m) (without m w)) (m, step (follow (step N m) (without m w)) x) : Nat × Place) =
      (m, follow (step N m) (without m (w ++ [x])))
    have e : without m (w ++ [x]) = without m w ++ without m [x] := List.filter_append ..
    rw [e]
    cases c : Nat.beq m x with
    | true =>
      show (m, _) = (m, _)
      rw [Nat.eq_of_beq_eq_true c, without_same, show without x [] = [] from rfl, List.append_nil]
    | false =>
      have ne : x ≠ m := fun e => by rw [e, Nat.beq_refl] at c; cases c
      rw [without_other ne, show without m [] = [] from rfl, follow_snoc]

theorem each_all {f : Nat → List Nat → Bool} : ∀ {l seen : List Nat}, each f l seen = true → ∀ x ∈ l,
    ∃ r, f x r = true ∧ ∀ y, y ∈ seen ∨ y ∈ l → y ≠ x → y ∈ r
  | a :: l, seen, h, x, hx => by
    replace h : (when% (f a (List.rec l (fun y _ r => y :: r) seen)) (each f l (a :: seen)) false : Bool) = true := h
    obtain ⟨h₁, h₂⟩ := when_true h
    have mem : ∀ {s : List Nat} {z : Nat}, z ∈ s ∨ z ∈ l → z ∈ (List.rec l (fun y _ r => y :: r) s : List Nat) := fun {s z} h => by
      induction s with
      | nil => exact h.elim nofun id
      | cons b s ih =>
        rcases h with h | h
        · exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (ih (.inl h))
        · exact List.mem_cons_of_mem _ (ih (.inr h))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, h₁, fun y hy ne => mem (hy.imp id fun h => (List.mem_cons.mp h).resolve_left ne)⟩
    · obtain ⟨r, hr, sub⟩ := each_all h₂ x hx
      refine ⟨r, hr, fun y hy ne => sub y ?_ ne⟩
      rcases hy with hy | hy
      · exact .inl (List.mem_cons_of_mem _ hy)
      · exact (List.mem_cons.mp hy).elim (fun e => .inl (e ▸ List.mem_cons_self)) .inr

theorem bounded_from {N : Place} {D : Nat} {xs : List Nat} : ∀ {n : Nat} {l w : List Nat}, bounded D n l (places N xs w) = true →
    ∀ {v : List Nat}, v.length ≤ n → (w ++ v).Nodup → (∀ x ∈ v, x ∈ l) → load (weight N) xs (w ++ v) ≤ D
  | n, _, w, h, [], _, _, _ => by
    rw [List.append_nil, ← places_load]
    cases n with
    | zero => exact Nat.le_of_ble_eq_true h
    | succ n => exact Nat.le_of_ble_eq_true (when_true h).1
  | 0, _, _, _, _ :: _, hn, _, _ => absurd hn (Nat.not_succ_le_zero _)
  | n + 1, l, w, h, x :: v, hn, hd, hl => by
    obtain ⟨r, hr, sub⟩ := each_all (when_true h).2 x (hl x List.mem_cons_self)
    obtain ⟨_, hv, apart⟩ := List.nodup_append.mp hd
    have hx : x ∉ w := fun h => apart x h x List.mem_cons_self rfl
    replace hr : bounded D n r (more x (places N xs w)) = true := hr
    rw [more_places hx] at hr
    have e : w ++ x :: v = (w ++ [x]) ++ v := by rw [List.append_assoc]; rfl
    rw [e] at hd ⊢
    exact bounded_from hr (Nat.le_of_succ_le_succ hn) hd fun y hy => sub y (.inr (hl y (List.mem_cons_of_mem _ hy)))
      fun e => (List.nodup_cons.mp hv).1 (e ▸ hy)

/-- **If the walk ends well, no load is more than `D`.** -/
theorem bounded_sound {N : Place} {D n : Nat} {xs : List Nat} (h : bounded D n xs (places N xs []) = true) {w : List Nat}
    (hn : w.length ≤ n) (hd : w.Nodup) (hx : ∀ x ∈ w, x ∈ xs) : load (weight N) xs w ≤ D := bounded_from (w := []) h hn hd hx

end Cleap.Trace.Obs.FieldsEnv.Weights
