import Cleap.Bridge.REP176Bids

/-!
# Cleap.Bridge.REP187Lanes: many lower bounds in one walk (step REP187)

doc/TASK-LEAN-AFTER-1508.md; doc/DESIGN.md D24, D33, Q22. Step REP176 has a walk through all tails for each case. Its time goes into finding
the demands of each tail, and these are the same in each case. Here a demand has one large number with a **lane** of 48 bits for each case.
Adding two such numbers adds all lanes.

* `lane i N`: the lane number `i`. **`lane_add`**: lanes add up, if no lane gets too large.
* `under a b`: `a` has no bit that `b` doesn't have. **`lane_under`**: then no lane of `a` is larger than that of `b`.
* **`pass`**: the walk. A load is allowed if it is under a mask. All tails have the mask `usual`, except those of a list `E`. A mask can
  allow a case more, for a tail that it leaves out, or nothing, for a tail that it has.
* **`pass_sound`**: what the walk says of each lane: a bound for each load, and all weights of the lane.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Weights

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## Lanes -/

/-- The size of a lane: 48 bits. -/
abbrev Wide : Nat := 281474976710656

/-- The lane number `i` of a number. -/
def lane : Nat → Nat → Nat
  | 0, N => N % Wide
  | i + 1, N => lane i (N / Wide)

theorem lane_lt : ∀ (i N : Nat), lane i N < Wide
  | 0, _ => Nat.mod_lt _ (by decide)
  | i + 1, _ => lane_lt i _

theorem lane_zero : ∀ i, lane i 0 = 0
  | 0 => rfl
  | i + 1 => (congrArg (lane i) (Nat.zero_div _)).trans (lane_zero i)

/-- **Lanes add up**, if no lane gets too large. -/
theorem lane_add : ∀ {i a b : Nat}, (∀ j, lane j a + lane j b < Wide) → lane i (a + b) = lane i a + lane i b
  | 0, _, _, h => by
    have := h 0
    unfold lane at this ⊢
    unfold Wide at this ⊢
    omega
  | i + 1, a, b, h => by
    have e : (a + b) / Wide = a / Wide + b / Wide := by
      have := h 0
      unfold lane at this
      unfold Wide at this ⊢
      omega
    show lane i ((a + b) / Wide) = _
    rw [e]
    exact lane_add fun j => h (j + 1)

/-- **A sum of numbers with small lanes.** -/
theorem lane_sum {β : Type} {f : β → Nat} {c : Nat} : ∀ {l : List β}, (∀ x ∈ l, ∀ j, lane j (f x) ≤ c) → c * l.length < Wide →
    ∀ i, lane i (sum f l) = sum (fun x => lane i (f x)) l
  | [], _, _, i => lane_zero i
  | x :: l, h, few, i => by
    rw [List.length_cons, Nat.mul_succ] at few
    have ih := lane_sum (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_le_of_lt (Nat.le_add_right ..) few)
    have small (j : Nat) : sum (fun x => lane j (f x)) l ≤ c * l.length := by
      rw [← sum_same (n := c)]
      exact sum_le fun y hy => h y (List.mem_cons_of_mem _ hy) j
    rw [sum_cons, sum_cons, lane_add, ih]
    intro j
    rw [ih]
    have := small j
    have := h x List.mem_cons_self j
    omega

/-- The first number has no bit that the second one doesn't have. -/
def under (a b : Nat) : Bool := Nat.beq (Nat.land a b) a

theorem lane_and : ∀ (i : Nat) (a b : Nat), lane i (a &&& b) = lane i a &&& lane i b
  | 0, _, _ => Nat.and_mod_two_pow (n := 48)
  | i + 1, _, _ => (congrArg (lane i) (Nat.and_div_two_pow (n := 48))).trans (lane_and i _ _)

/-- **Then no lane is larger.** -/
theorem lane_under {a b : Nat} (h : under a b = true) (i : Nat) : lane i a ≤ lane i b := by
  have e : a &&& b = a := Nat.eq_of_beq_eq_true h
  have := lane_and i a b
  rw [e] at this
  exact this ▸ Nat.and_le_right

/-- The same number in `k` lanes. -/
def lanes (v : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => v + Wide * lanes v k

theorem lane_lanes {v : Nat} (hv : v < Wide) : ∀ {k i : Nat}, lane i (lanes v k) ≤ v
  | 0, i => Nat.le_trans (Nat.le_of_eq (lane_zero i)) (Nat.zero_le _)
  | k + 1, 0 => by
    show (v + Wide * lanes v k) % Wide ≤ v
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    exact Nat.le_refl _
  | k + 1, i + 1 => by
    show lane i ((v + Wide * lanes v k) / Wide) ≤ v
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hv, Nat.zero_add]
    exact lane_lanes hv

/-! ## The walk -/

/-- Tails with a mask. -/
abbrev Masked := List (List Nat × Nat)

/-- What is left of the tails that begin with `x`. -/
noncomputable def beyond (x : Nat) (E : Masked) : Masked :=
  List.rec [] (fun w _ r => List.rec r (fun y u _ => when% (Nat.beq y x) ((u, w.2) :: r) r) w.1) E

/-- The mask of the empty tail. -/
noncomputable def maskOf (usual : Nat) (E : Masked) : Nat := List.rec usual (fun w _ r => List.rec w.2 (fun _ _ _ => r) w.1) E

/-- Whether the weights are under the mask `usual`. -/
noncomputable def thin (usual : Nat) (l : List (Nat × Place)) : Bool :=
  List.rec true (fun p _ r => when% (under p.2.weight usual) r false) l

/-- **The walk.** `own`: the places of the fields of the tail. `rest`: those of the others. `E`: the ends of the tails with a mask. -/
noncomputable def pass (usual n : Nat) : List Place → List (Nat × Place) → Masked → Nat :=
  Nat.rec (motive := fun _ => List Place → List (Nat × Place) → Masked → Nat)
    (fun own rest E => when% (when% (under (Nat.add (heavy own) (spare rest)) (maskOf usual E)) (thin usual rest) false) (Nat.succ (spare rest)) 0)
    (fun _ next own rest E =>
      when% (when% (under (Nat.add (heavy own) (spare rest)) (maskOf usual E)) (thin usual rest) false)
        (join (Nat.succ (spare rest)) (turns (fun x p others => next (p :: on x own) others (beyond x E)) rest [])) 0) n

/-- The mask of a tail. -/
noncomputable def mask (usual : Nat) (E : Masked) (w : List Nat) : Nat :=
  List.rec (motive := fun _ => Masked → Nat) (maskOf usual) (fun x _ next E => next (beyond x E)) w E

theorem mask_ends {usual : Nat} : ∀ {w : List Nat} {E : Masked}, maskOf usual (List.foldl (fun E x => beyond x E) E w) = mask usual E w
  | [], _ => rfl
  | y :: w, E => mask_ends (w := w) (E := beyond y E)

theorem thin_all {usual : Nat} : ∀ {l : List (Nat × Place)}, thin usual l = true → ∀ p ∈ l, under p.2.weight usual = true
  | [], _, _, h => nomatch h
  | p :: l, h, q, hq => by
    obtain ⟨a, b⟩ := when_true h
    exact (List.mem_cons.mp hq).elim (· ▸ a) (thin_all (l := l) b q)

theorem beyond_find {x : Nat} {w : List Nat} : ∀ {E : Masked},
    ((beyond x E).find? fun p => decide (p.1 = w)).map Prod.snd = (E.find? fun p => decide (p.1 = x :: w)).map Prod.snd
  | [] => rfl
  | ([], v) :: E => by
    rw [List.find?_cons, show decide (([] : List Nat) = x :: w) = false from decide_eq_false nofun]
    exact beyond_find (E := E)
  | (y :: u, v) :: E => by
    rw [show beyond x ((y :: u, v) :: E) = (when% (Nat.beq y x) ((u, v) :: beyond x E) (beyond x E) : Masked) from rfl, List.find?_cons]
    cases c : Nat.beq y x with
    | true =>
      cases Nat.eq_of_beq_eq_true c
      show ((((u, v) :: beyond x E).find? fun p => decide (p.1 = w)).map Prod.snd) = _
      rw [List.find?_cons]
      by_cases e : u = w
      · rw [show decide ((u, v).1 = w) = true from decide_eq_true e, show decide ((x :: u, v).1 = x :: w) = true from
          decide_eq_true (congrArg (x :: ·) e)]
        rfl
      · rw [show decide ((u, v).1 = w) = false from decide_eq_false e, show decide ((x :: u, v).1 = x :: w) = false from
          decide_eq_false fun h => e (List.cons.inj h).2]
        exact beyond_find (E := E)
    | false =>
      have ne : y ≠ x := fun e => by rw [e, Nat.beq_refl] at c; cases c
      rw [show decide ((y :: u, v).1 = x :: w) = false from decide_eq_false fun h => ne (List.cons.inj h).1]
      exact beyond_find (E := E)

/-- **The mask of a tail** is the first one that `E` has for it. -/
theorem mask_find {usual : Nat} : ∀ {w : List Nat} {E : Masked},
    mask usual E w = ((E.find? fun p => decide (p.1 = w)).map Prod.snd).getD usual
  | [], [] => rfl
  | [], ([], _) :: _ => rfl
  | [], (_ :: _, _) :: E => mask_find (w := []) (E := E)
  | x :: w, E => (mask_find (w := w) (E := beyond x E)).trans (congrArg (Option.getD · usual) beyond_find)

theorem find_mem {w : List Nat} {p : List Nat × Nat} {E : Masked} (e : E.find? (fun p => decide (p.1 = w)) = some p) : (w, p.2) ∈ E := by
  have s := List.find?_some e
  have s : p.1 = w := of_decide_eq_true s
  exact s ▸ List.mem_of_find?_eq_some e

theorem mask_or {usual : Nat} {w : List Nat} {E : Masked} : mask usual E w = usual ∨ (w, mask usual E w) ∈ E := by
  rw [mask_find]
  cases e : E.find? fun p => decide (p.1 = w) with
  | none => exact .inl rfl
  | some p => exact .inr (find_mem e)

/-- A tail that is in the list has a mask of the list. -/
theorem mask_mem {usual : Nat} {w : List Nat} {E : Masked} (h : w ∈ E.map Prod.fst) : (w, mask usual E w) ∈ E := by
  rw [mask_find]
  cases e : E.find? fun p => decide (p.1 = w) with
  | none =>
    obtain ⟨p, hp, hw⟩ := List.mem_map.mp h
    exact absurd (decide_eq_true hw) (List.find?_eq_none.mp e p hp)
  | some p => exact find_mem e

/-- What is right for a tail. -/
def Fine (usual : Nat) (N : Place) (E : Masked) (xs w : List Nat) : Prop :=
  under (load (weight N) xs w) (mask usual E w) = true ∧ ∀ m ∈ xs, m ∉ w → under (weight N m w) usual = true

variable {usual : Nat} {N : Place} {E : Masked} {xs : List Nat}

theorem pass_from : ∀ {n : Nat} {o l w : List Nat} {k : Nat},
    pass usual n (o.map (at_ N w)) (l.map fun m => (m, at_ N w m)) (List.foldl (fun E x => beyond x E) E w) = k + 1 → (o ++ l).Perm xs →
      (o ++ l).Nodup → (∀ m, m ∈ o ↔ m ∈ w) →
        (∀ v ∈ onward n l w, Fine usual N E xs v) ∧ k = sum (fun v => sum (self N v) xs) (onward n l w) := by
  have here {o l w : List Nat} (p : (o ++ l).Perm xs) (hn : (o ++ l).Nodup) (ho : ∀ m, m ∈ o ↔ m ∈ w)
      (h : (when% (under (Nat.add (heavy (o.map (at_ N w))) (spare (l.map fun m => (m, at_ N w m))))
        (maskOf usual (List.foldl (fun E x => beyond x E) E w))) (thin usual (l.map fun m => (m, at_ N w m))) false : Bool) = true) :
      Fine usual N E xs w ∧ spare (l.map fun m => (m, at_ N w m)) = sum (self N w) xs := by
    obtain ⟨h, t⟩ := when_true h
    have b : ∀ m ∈ l, (at_ N w m).weight = weight N m w := fun m hm => by
      have no : m ∉ w := fun h => (List.nodup_append.mp hn).2.2 m ((ho m).mpr h) m hm rfl
      exact congrArg (fun u => (follow (step N m) u).weight) (without_self no)
    refine ⟨⟨?_, fun m hm no => ?_⟩, ?_⟩
    · have e : load (weight N) xs w = Nat.add (heavy (o.map (at_ N w))) (spare (l.map fun m => (m, at_ N w m))) := by
        rw [heavy_map, spare_map]
        unfold load
        rw [← sum_perm p, sum_append]
        rfl
      rw [e, ← mask_ends]
      exact h
    · have hm : m ∈ l := (List.mem_append.mp (p.mem_iff.mpr hm)).resolve_left fun h => no ((ho m).mp h)
      exact b m hm ▸ thin_all t _ (List.mem_map_of_mem (f := fun m => (m, at_ N w m)) hm)
    · rw [spare_map, ← sum_perm p, sum_append]
      have a : sum (self N w) o = 0 := by
        have : sum (self N w) o ≤ sum (fun _ => 0) o := sum_le fun m hm => Nat.le_of_eq (ite_eq_left ((ho m).mp hm))
        rw [sum_same, Nat.zero_mul] at this
        exact Nat.le_zero.mp this
      have b : ∀ m ∈ l, (at_ N w m).weight = self N w m := fun m hm => (b m hm).trans
        (ite_eq_right fun h => (List.nodup_append.mp hn).2.2 m ((ho m).mpr h) m hm rfl).symm
      rw [a, Nat.zero_add]
      exact Nat.le_antisymm (sum_le fun m hm => Nat.le_of_eq (b m hm)) (sum_le fun m hm => Nat.le_of_eq (b m hm).symm)
  intro n
  induction n with
  | zero =>
    intro o l w k h p hn ho
    obtain ⟨c, e⟩ := when_some h
    obtain ⟨r, s⟩ := here p hn ho c
    refine ⟨fun v hv => List.mem_singleton.mp hv ▸ r, ?_⟩
    exact (Nat.succ.inj e).symm.trans s
  | succ n ih =>
    intro o l w k h p hn ho
    obtain ⟨c, e⟩ := when_some h
    obtain ⟨r, s⟩ := here p hn ho c
    obtain ⟨i, j, ei, ej, rfl⟩ := join_some e
    rw [s] at ei
    have go : ∀ (t seen : List Nat) (j : Nat), (seen.reverse ++ t).Perm l →
        turns (fun x p others => pass usual n (p :: on x (o.map (at_ N w))) others (beyond x (List.foldl (fun E x => beyond x E) E w)))
          (t.map fun m => (m, at_ N w m)) (seen.map fun m => (m, at_ N w m)) = j + 1 →
        (∀ v ∈ turn (fun x others => onward n others (w ++ [x])) t seen, Fine usual N E xs v) ∧
          j = sum (fun v => sum (self N v) xs) (turn (fun x others => onward n others (w ++ [x])) t seen) := by
      intro t
      induction t with
      | nil => exact fun _ j _ h => ⟨nofun, (Nat.succ.inj h).symm⟩
      | cons x t it =>
        intro seen j q h
        obtain ⟨a, b, ea, eb, rfl⟩ := join_some h
        have q' : (x :: (seen ++ t)).Perm l :=
          (((seen.reverse_perm.symm.append_right t).cons x).trans List.perm_middle.symm).trans q
        have p' : ((x :: o) ++ (seen ++ t)).Perm xs := (List.perm_middle.symm.trans (q'.append_left o)).trans p
        have hn' : ((x :: o) ++ (seen ++ t)).Nodup := p'.nodup_iff.mpr (p.nodup_iff.mp hn)
        obtain ⟨hx, _⟩ := List.nodup_cons.mp hn'
        have ea' : pass usual n ((x :: o).map (at_ N (w ++ [x]))) ((seen ++ t).map fun m => (m, at_ N (w ++ [x]) m))
            (List.foldl (fun E x => beyond x E) E (w ++ [x])) = a + 1 := by
          rw [← ea, List.foldl_append]
          have e₁ : (x :: o).map (at_ N (w ++ [x])) = at_ N w x :: on x (o.map (at_ N w)) := by
            rw [on_map, List.map_cons, ← at_same]
            exact congrArg _ (List.map_congr_left fun m hm => (at_step fun e => hx (List.mem_append_left _ (by rw [e]; exact hm))).symm)
          have e₂ : ((seen ++ t).map fun m => (m, at_ N (w ++ [x]) m)) =
              off x (seen.map fun m => (m, at_ N w m)) (off x (t.map fun m => (m, at_ N w m)) []) := by
            have : off x (t.map fun m => (m, at_ N w m)) [] = t.map fun m => (m, step (at_ N w m) x) := by
              have := off_map (f := at_ N w) (x := x) (r := []) (l := t)
              rwa [List.append_nil] at this
            rw [this, off_map]
            exact List.map_congr_left fun m hm => Prod.ext rfl (at_step fun e => hx (List.mem_append_right _ (by rw [e]; exact hm))).symm
          rw [e₁, e₂]
          rfl
        obtain ⟨r₁, s₁⟩ := ih ea' p' hn' fun m => by
          rw [List.mem_cons, List.mem_append, List.mem_singleton, ho]
          exact ⟨Or.symm, Or.symm⟩
        obtain ⟨r₂, s₂⟩ := it (x :: seen) b (by rwa [List.reverse_cons, List.append_assoc]) eb
        refine ⟨fun v hv => (List.mem_append.mp hv).elim (r₁ v) (r₂ v), ?_⟩
        rw [sum_flat, s₁, s₂]
    obtain ⟨r', s'⟩ := go l [] j (.refl _) ej
    refine ⟨fun v hv => (List.mem_cons.mp hv).elim (· ▸ r) (r' v), ?_⟩
    rw [show onward (n + 1) l w = w :: _ from rfl, sum_cons, ← s', (Nat.succ.inj ei).symm]

/-- The weights of one lane. -/
noncomputable def weightOf (N : Place) (i m : Nat) (u : List Nat) : Nat := lane i (weight N m u)

/-- **What the walk says of each lane.** `c`: no lane of `usual` is larger. There are few enough tails, so that no sum gets too large. -/
theorem pass_sound {n k c : Nat} (h : pass usual n [] (start N xs) E = k + 1) (hx : xs.Nodup) (hn : xs.length ≤ n)
    (hc : ∀ i, lane i usual ≤ c) (few : c * xs.length * (onward n xs []).length < Wide) (i : Nat) :
    (∀ w : List Nat, w.Nodup → (∀ x ∈ w, x ∈ xs) → load (weightOf N i) xs w ≤ lane i (mask usual E w)) ∧
      lane i k ≤ total (weightOf N i) xs := by
  obtain ⟨r, s⟩ := pass_from (E := E) (o := []) (w := []) (xs := xs) h (.refl _) hx fun _ => .rfl
  have pos : 0 < (onward n xs []).length := List.length_pos_of_mem (mem_onward (u := []) (Nat.zero_le _) .nil nofun)
  have small : c * xs.length < Wide := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ pos) few
  -- each weight is small, in each lane: it is one of the tail without its field
  have each (w : List Nat) (hw : w.Nodup) (hs : ∀ x ∈ w, x ∈ xs) (m : Nat) (hm : m ∈ xs) (j : Nat) : lane j (weight N m (without m w)) ≤ c := by
    have f := (r (without m w) (mem_onward (w := []) (Nat.le_trans (length_le_of_nodup (hw.sublist List.filter_sublist)
      fun x hx => hs x (mem_without.mp hx).1) hn) (hw.sublist List.filter_sublist) fun x hx => hs x (mem_without.mp hx).1)).2 m hm
        fun h => (mem_without.mp h).2 rfl
    exact Nat.le_trans (lane_under f j) (hc j)
  refine ⟨fun w hw hs => ?_, ?_⟩
  · have f := (r w (mem_onward (w := []) (Nat.le_trans (length_le_of_nodup hw hs) hn) hw hs)).1
    have := lane_under f i
    unfold load at this
    rwa [lane_sum (c := c) (fun m hm j => each w hw hs m hm j) small] at this
  · have none (v : List Nat) (hv : v ∈ onward n xs []) (m : Nat) (hm : m ∈ xs) (j : Nat) : lane j (self N v m) ≤ c := by
      unfold self
      by_cases c' : m ∈ v
      · rw [ite_eq_left c', lane_zero]; exact Nat.zero_le _
      · rw [ite_eq_right c']; exact Nat.le_trans (lane_under ((r v hv).2 m hm c') j) (hc j)
    have inner (v : List Nat) (hv : v ∈ onward n xs []) (j : Nat) : lane j (sum (self N v) xs) = sum (fun m => lane j (self N v m)) xs :=
      lane_sum (none v hv) small j
    rw [s, lane_sum (c := c * xs.length) (fun v hv j => by
      rw [inner v hv j, ← sum_same (n := c)]; exact sum_le fun m hm => none v hv m hm j) few]
    refine Nat.le_trans (sum_le fun v hv => Nat.le_of_eq (inner v hv i)) ?_
    rw [sum_swap]
    refine sum_le fun m _ => ?_
    rw [sum_split (p := fun v => !decide (m ∈ v))]
    have a : sum (fun v => lane i (self N v m)) ((onward n xs []).filter fun v => !!decide (m ∈ v)) = 0 := by
      have : sum (fun v => lane i (self N v m)) ((onward n xs []).filter fun v => !!decide (m ∈ v)) ≤ sum (fun _ => 0) _ :=
        sum_le fun v hv => Nat.le_of_eq ((congrArg (lane i)
          (ite_eq_left (of_decide_eq_true ((Bool.not_not _).symm.trans (List.mem_filter.mp hv).2)))).trans (lane_zero i))
      rw [sum_same, Nat.zero_mul] at this
      exact Nat.le_zero.mp this
    rw [a, Nat.add_zero]
    have no {v : List Nat} (hv : v ∈ (onward n xs []).filter fun v => !decide (m ∈ v)) : m ∉ v :=
      of_decide_eq_false (Bool.not_eq_true' _ ▸ (List.mem_filter.mp hv).2)
    refine Nat.le_trans (sum_le (g := weightOf N i m) fun v hv => Nat.le_of_eq (congrArg (lane i) (ite_eq_right (no hv)))) ?_
    refine sum_sub ((onward_nodup hx).sublist List.filter_sublist) fun v hv => Extra.mem_targets.mpr ?_
    obtain ⟨u, e, hu, sub⟩ := of_onward (List.mem_filter.mp hv).1 hx
    cases e
    exact ⟨hu, fun x hx => ⟨sub x hx, fun e => no hv (e ▸ hx)⟩⟩

/-! ## The walk in seven parts -/

/-- **The part of the tails that begin with `x`.** The other fields are `seen` and `l`, in the order of the walk. -/
noncomputable def part (usual n : Nat) (N : Place) (E : Masked) (x : Nat) (seen l : List Nat) : Nat :=
  pass usual n [step N x] (off x (start N seen) (off x (start N l) [])) (beyond x E)

/-- What the walk looks at for the empty tail. -/
noncomputable def root (usual : Nat) (N : Place) (E : Masked) (xs : List Nat) : Bool :=
  when% (under (Nat.add 0 (spare (start N xs))) (maskOf usual E)) (thin usual (start N xs)) false

/-- **The walk from its parts**, for seven fields. So no proof has to go through all tails. -/
theorem pass_parts {s a b c d e f g : Nat} (r : root usual N E [0, 1, 2, 3, 4, 5, 6] = true)
    (hs : spare (start N [0, 1, 2, 3, 4, 5, 6]) = s) (h₀ : part usual 6 N E 0 [] [1, 2, 3, 4, 5, 6] = a + 1)
    (h₁ : part usual 6 N E 1 [0] [2, 3, 4, 5, 6] = b + 1) (h₂ : part usual 6 N E 2 [1, 0] [3, 4, 5, 6] = c + 1)
    (h₃ : part usual 6 N E 3 [2, 1, 0] [4, 5, 6] = d + 1) (h₄ : part usual 6 N E 4 [3, 2, 1, 0] [5, 6] = e + 1)
    (h₅ : part usual 6 N E 5 [4, 3, 2, 1, 0] [6] = f + 1) (h₆ : part usual 6 N E 6 [5, 4, 3, 2, 1, 0] [] = g + 1) :
    pass usual 7 [] (start N [0, 1, 2, 3, 4, 5, 6]) E = s + (a + (b + (c + (d + (e + (f + g)))))) + 1 := by
  have h : pass usual 7 [] (start N [0, 1, 2, 3, 4, 5, 6]) E = (when% (root usual N E [0, 1, 2, 3, 4, 5, 6])
      (join (Nat.succ (spare (start N [0, 1, 2, 3, 4, 5, 6]))) (join (part usual 6 N E 0 [] [1, 2, 3, 4, 5, 6])
        (join (part usual 6 N E 1 [0] [2, 3, 4, 5, 6]) (join (part usual 6 N E 2 [1, 0] [3, 4, 5, 6])
          (join (part usual 6 N E 3 [2, 1, 0] [4, 5, 6]) (join (part usual 6 N E 4 [3, 2, 1, 0] [5, 6])
            (join (part usual 6 N E 5 [4, 3, 2, 1, 0] [6]) (join (part usual 6 N E 6 [5, 4, 3, 2, 1, 0] []) 1)))))))) 0 : Nat) := rfl
  rw [h, r, hs, h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  rfl

end Cleap.Trace.Obs.FieldsEnv.Weights
