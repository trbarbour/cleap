import Cleap.Bridge.REP80Trees

/-!
# Cleap.Bridge.REP80Nine: nine tests give the result, and the result after the second field (step REP80)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. Two pieces in one environment of two shared fields, as trees
(REP80Trees). A test is a list of demands, and `seen` is the tree that a client sees: the places of the tosses, and the
values at the ends. It does not show where one demand ends and the next begins.

* `nine`: `1`, `2`, `12`, `21y`, `1y`, `1y2`, `2y1`, `y12`, `yy`.
* `Leaves`: the second field is known at the start, or some run of the first field leaves a choice in it.
* **`nine_give`**: if the nine tests agree and `Leaves` holds, `y` and `2y` agree too.
* `Loc`: what the tests say about two parts of the pieces that are reached by the same own tosses.
* `know₁`, `know₂`: if one part always reads a field, so does the other one.
* `stop`: what follows if one part ends while the other one goes on.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S}

/-! ## Tests -/

/-- A demand: a field, or the piece itself. -/
inductive Dem where
  | fld (l : Bool)
  | res
  deriving DecidableEq

def step (W : World S) (P : Pc) : Dem → S → Tr (Bool × S)
  | .fld l, s => W.ask l s
  | .res, s => run W P s

/-- What a client sees of a list of demands: the tree of all choices, with the values at its ends. -/
def seen (W : World S) (P : Pc) : List Dem → S → Tr (List Bool)
  | [], _ => .leaf []
  | d :: ds, s => (step W P d s).bind fun x => (seen W P ds x.2).map (x.1 :: ·)

/-- The nine tests, with `x₁` as `false` and `x₂` as `true`. -/
def nine : List (List Dem) :=
  [[.fld false], [.fld true], [.fld false, .fld true], [.fld true, .fld false, .res], [.fld false, .res],
    [.fld false, .res, .fld true], [.fld true, .res, .fld false], [.res, .fld false, .fld true], [.res, .res]]

/-- The second field is known, or some run of the first field leaves a choice in it. -/
def Leaves (W : World S) (s : S) : Prop := Knows W true s ∨ ∃ t, (W.ask false s).Mem t ∧ ¬ Knows W true t.2

theorem cons_inj {b : Bool} : ∀ x y : List Bool, b :: x = b :: y → x = y := fun _ _ h => by injection h

/-- After a field, the environment is the same for both. -/
theorem after_field {P P' : Pc} {l : Bool} {ds : List Dem} {s : S}
    (h : seen W P (.fld l :: ds) s = seen W P' (.fld l :: ds) s) :
    ∀ x, (W.ask l s).Mem x → seen W P ds x.2 = seen W P' ds x.2 :=
  fun x hx => map_inj cons_inj (same_below h x hx)

instance (l : Bool) (s : S) : Decidable (Knows W l s) :=
  decidable_of_iff ((W.ask l s).size ≤ 1) ⟨knows_of_size, fun h => Nat.le_of_eq h.size⟩

theorem all_or {β : Type} (p : β → Prop) [DecidablePred p] : ∀ t : Tr β, (∀ x, t.Mem x → p x) ∨ ∃ x, t.Mem x ∧ ¬ p x
  | .leaf y => if h : p y then .inl fun x hx => by cases hx; exact h else .inr ⟨y, rfl, h⟩
  | .node _ l r => match all_or p l, all_or p r with
    | .inr ⟨x, hx, h⟩, _ => .inr ⟨x, .inl hx, h⟩
    | _, .inr ⟨x, hx, h⟩ => .inr ⟨x, .inr hx, h⟩
    | .inl h, .inl h' => .inl fun x hx => hx.elim (h x) (h' x)

/-- The values at the ends. -/
def res (t : Tr (Bool × S)) : Tr Bool := t.map Prod.fst

theorem size_res {t u : Tr (Bool × S)} (h : res t = res u) : t.size = u.size :=
  (size_map _ _).symm.trans ((congrArg size h).trans (size_map _ _))

theorem res_of_seen {P P' : Pc} {s s' : S} (h : seen W P [.res] s = seen W P' [.res] s') :
    res (run W P s) = res (run W P' s') := by
  have h : (run W P s).bind (fun x => Tr.leaf [x.1]) = (run W P' s').bind fun x => Tr.leaf [x.1] := h
  have : Rel (fun x x' => [x.1] = [x'.1]) (run W P s) (run W P' s') := rel_map h
  exact this.bind fun x y _ _ e => by injection e with e; exact congrArg _ e

/-- What a client sees of the fields after an end. -/
def rest (W : World S) (x : Bool × S) : Tr (List Bool) :=
  ((W.ask false x.2).bind fun z => (W.ask true z.2).map fun w => [z.1, w.1]).map (x.1 :: ·)
/-- What a client sees of one more run after an end. -/
def rerun (W : World S) (R : Pc) (x : Bool × S) : Tr (List Bool) := (seen W R [.res] x.2).map (x.1 :: ·)
/-- The same value, and the same of `x₂` after it. -/
def Like₂ (W : World S) (x x' : Bool × S) : Prop := x.1 = x'.1 ∧ res (W.ask true x.2) = res (W.ask true x'.2)

theorem size_rerun {R : Pc} {x : Bool × S} : (rerun W R x).size = (run W R x.2).size := by
  unfold rerun
  rw [size_map]
  exact size_map (fun y : Bool × S => [y.1]) _

theorem head_of {β : Type} {f g : β → List Bool} {t u : Tr β} {b c : Bool} (h : t.map (fun x => b :: f x) =
    u.map fun x => c :: g x) : b = c := by
  obtain ⟨x, hx⟩ := t.exists_mem
  obtain ⟨y, _, e⟩ := (rel_map h).partner hx
  injection e

theorem head_map {t u : Tr (List Bool)} {b c : Bool} (h : t.map (b :: ·) = u.map (c :: ·)) : b = c := head_of h

theorem rerun_res {R R' : Pc} {x x' : Bool × S} (h : rerun W R x = rerun W R' x') :
    x.1 = x'.1 ∧ res (run W R x.2) = res (run W R' x'.2) := by
  have e := head_map h
  unfold rerun at h
  rw [e] at h
  exact ⟨e, res_of_seen (map_inj cons_inj h)⟩

/-! ## Parts of the pieces -/

/-- **What the tests say about two parts** `P` and `P'` of the pieces `R` and `R'`. -/
structure Loc (W : World S) (s : S) (R R' P P' : Pc) : Prop where
  sub : ∀ {t x}, (run W P t).Mem x → (run W R t).Mem x
  sub' : ∀ {t x}, (run W P' t).Mem x → (run W R' t).Mem x
  sk : ∀ l v, skip l v P ≤ skip l v R
  sk' : ∀ l v, skip l v P' ≤ skip l v R'
  one : ∀ t, (W.ask false s).Mem t → Rel (Like₂ W) (run W P t.2) (run W P' t.2)
  onetwo : ∀ t, (W.ask false s).Mem t → ∀ u, (W.ask true t.2).Mem u → res (run W P u.2) = res (run W P' u.2)
  twoone : ∀ t, (W.ask true s).Mem t → ∀ u, (W.ask false t.2).Mem u → res (run W P u.2) = res (run W P' u.2)
  two : ∀ t, (W.ask true s).Mem t → seen W P [.res, .fld false] t.2 = seen W P' [.res, .fld false] t.2
  rests : (run W P s).bind (rest W) = (run W P' s).bind (rest W)
  reruns : (run W P s).bind (rerun W R) = (run W P' s).bind (rerun W R')

variable {s : S} {R R' P P' : Pc}

theorem Loc.symm (h : Loc W s R R' P P') : Loc W s R' R P' P where
  sub := h.sub'
  sub' := h.sub
  sk := h.sk'
  sk' := h.sk
  one t ht := (h.one t ht).symm.imp fun _ _ _ _ e => ⟨e.1.symm, e.2.symm⟩
  onetwo t ht u hu := (h.onetwo t ht u hu).symm
  twoone t ht u hu := (h.twoone t ht u hu).symm
  two t ht := (h.two t ht).symm
  rests := h.rests.symm
  reruns := h.reruns.symm

/-- The two sides of a toss. -/
theorem Loc.toss {p q : Option Nat} {A B A' B' : Pc} (h : Loc W s R R' (.toss p A B) (.toss q A' B')) :
    p = q ∧ Loc W s R R' A A' ∧ Loc W s R R' B B' := by
  have e₁ := h.rests
  have e₂ := h.reruns
  have parts : ∀ {t}, res (run W (.toss p A B) t) = res (run W (.toss q A' B') t) →
      res (run W A t) = res (run W A' t) ∧ res (run W B t) = res (run W B' t) := fun e => by
    injection e with _ a b; exact ⟨a, b⟩
  have parts₂ : ∀ {t}, seen W (.toss p A B) [.res, .fld false] t = seen W (.toss q A' B') [.res, .fld false] t →
      seen W A [.res, .fld false] t = seen W A' [.res, .fld false] t ∧
        seen W B [.res, .fld false] t = seen W B' [.res, .fld false] t := fun e => by
    injection e with _ a b; exact ⟨a, b⟩
  injection e₁ with e₀ a₁ b₁
  injection e₂ with _ a₂ b₂
  exact ⟨e₀,
    ⟨fun hx => h.sub (.inl hx), fun hx => h.sub' (.inl hx), fun l v => Nat.le_trans (Nat.le_add_right ..) (h.sk l v),
      fun l v => Nat.le_trans (Nat.le_add_right ..) (h.sk' l v), fun t ht => (h.one t ht).2.1,
      fun t ht u hu => (parts (h.onetwo t ht u hu)).1, fun t ht u hu => (parts (h.twoone t ht u hu)).1,
      fun t ht => (parts₂ (h.two t ht)).1, a₁, a₂⟩,
    ⟨fun hx => h.sub (.inr hx), fun hx => h.sub' (.inr hx), fun l v => Nat.le_trans (Nat.le_add_left ..) (h.sk l v),
      fun l v => Nat.le_trans (Nat.le_add_left ..) (h.sk' l v), fun t ht => (h.one t ht).2.2,
      fun t ht u hu => (parts (h.onetwo t ht u hu)).2, fun t ht u hu => (parts (h.twoone t ht u hu)).2,
      fun t ht => (parts₂ (h.two t ht)).2, b₁, b₂⟩⟩

/-! ## A field that one part always reads -/

/-- After `x₁` and one run, a second run agrees. -/
theorem second (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask false s).Mem t) {Q Q' : Pc} {x x' : Bool × S}
    (hx : (run W Q t.2).Mem x) (hx' : (run W Q' t.2).Mem x') (e : Like₂ W x x') :
    (run W R x.2).size = (run W R' x'.2).size := by
  have k : Kn W (!true) t.1 t.2 := kn_of_mem ht
  refine (size_res (alike (l := true) (k.run hx) (k.run hx') e.2)).trans ?_
  rcases reach (l := true) k hx' with e' | ⟨w, hw⟩
  · rw [e']
    exact (hR.one t ht).sum fun _ _ _ _ _ => rfl
  · exact size_res (hR.onetwo t ht (w, x'.2) hw)

theorem byValue_size (R : Pc) : ByValue W fun s => (run W R s).size :=
  byValue_run (F := fun _ => 1) fun _ _ _ _ => rfl

/-- The runs of `R` after `P`, counted with the ways to read `x₁` afterwards. -/
theorem counted (P R : Pc) : ((W.ask false s).sum fun t => (run W P t.2).sum fun x => (run W R x.2).size) =
    (run W P s).sum fun x => (run W R x.2).sum fun y => (W.ask false y.2).size :=
  (run_swap (byValue_size R)).trans (sum_congr fun _ _ => run_swap (F := fun _ => 1) fun _ _ _ _ => rfl)

/-- **If one part always reads `x₁`, so does the other one.** -/
theorem know₁ (hR : Loc W s R R' R R') (h : Loc W s R R' P P') (k : ∀ x, (run W P s).Mem x → Knows W false x.2) :
    ∀ x, (run W P' s).Mem x → Knows W false x.2 := by
  have e₁ : ((W.ask false s).sum fun t => (run W P t.2).sum fun x => (run W R x.2).size) =
      (W.ask false s).sum fun t => (run W P' t.2).sum fun x => (run W R' x.2).size :=
    sum_congr fun t ht => (h.one t ht).sum fun x x' hx hx' e => second hR ht hx hx' e
  rw [counted, counted] at e₁
  have e₂ : ((run W P s).sum fun x => (run W R x.2).size) = (run W P' s).sum fun x => (run W R' x.2).size := by
    have := congrArg size h.reruns
    unfold size at this
    rw [sum_bind, sum_bind] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact sum_congr fun _ _ => size_rerun.symm
    · exact sum_congr fun _ _ => size_rerun
  have e₃ : ((run W P s).sum fun x => (run W R x.2).sum fun y => (W.ask false y.2).size) =
      (run W P s).sum fun x => (run W R x.2).size :=
    sum_congr fun x hx => sum_congr fun y hy => ((k x hx).run hy).size
  rw [e₃, e₂] at e₁
  intro x hx
  have le : ∀ z, (run W P' s).Mem z → (run W R' z.2).size ≤ (run W R' z.2).sum fun y => (W.ask false y.2).size :=
    fun z _ => sum_le fun y _ => size_pos _
  have := eq_of_sum (fun y _ => size_pos (W.ask false y.2)) (eq_of_sum le e₁ x hx) x (h.sub' (replay hx))
  exact knows_of_size (Nat.le_of_eq this.symm)

/-- **If one part always reads `x₂`, so does the other one**, provided that `x₁` leaves a choice in it. -/
theorem know₂ (hs : Leaves W s) (h : Loc W s R R' P P') (k : ∀ t x, (run W P t).Mem x → Knows W true x.2) :
    ∀ x, (run W P' s).Mem x → Knows W true x.2 := by
  intro x hx
  by_cases hn : Knows W true x.2
  · exact hn
  have : ∃ t, (W.ask false s).Mem t ∧ ¬ Knows W true t.2 ∧ 1 ≤ skip true t.1 P' := by
    rcases skip_of hx hn with ⟨e, i⟩ | ⟨y, hy, e, i⟩
    · rcases hs with hs | ⟨t, ht, hn'⟩
      · exact (hn (e ▸ hs)).elim
      · exact ⟨t, ht, hn', i _⟩
    · exact ⟨y, hy, e ▸ hn, i⟩
  obtain ⟨t, ht, hn', i⟩ := this
  obtain ⟨b, hb⟩ := mem_of_skip (l := true) (kn_of_mem ht) i
  obtain ⟨y, hy, e⟩ := (h.symm.one t ht).partner hb
  exact (hn' (knows_of_size (Nat.le_of_eq ((size_res e.2).trans (k _ y hy).size)))).elim

/-! ## One part ends, the other one goes on -/

/-- The value of the known field and then of the open one. -/
def tri (o : Bool) : List Bool → Bool × Bool × Bool
  | [b, v, w] => (b, cond o v w, cond o w v)
  | _ => (false, false, false)

theorem rest_tri {o v : Bool} {x : Bool × S} (h : Kn W (!o) v x.2) :
    (rest W x).map (tri o) = (W.ask o x.2).map fun z => (x.1, v, z.1) := by
  unfold rest map
  rw [bind_bind, bind_bind]
  cases o
  · refine bind_congr fun z hz => ?_
    rw [show W.ask true z.2 = _ from Kn.keep (show Kn W true v x.2 from h) hz]
    rfl
  · rw [show W.ask false x.2 = _ from h]
    show ((W.ask true x.2).bind _).bind _ = _
    rw [bind_bind]
    rfl

theorem mul_split {a U χ F U' m : Nat} (e : a + U * χ = U + F) (e' : a + U' * χ = m * U' + F) :
    U + U' * χ = m * U' + U * χ := by omega

/-- **One part ends at `x`, the other one goes on with the tree `D`**: `skip` and the number of ends of `D` are tied to
the number of ways to read the open field. -/
theorem stop {o v : Bool} {x : Bool × S} {D : Tr (Bool × S)} (hx : Kn W (!o) v x.2)
    (hD : ∀ y, D.Mem y → Knows W (!o) y.2) (c : rest W x = D.bind (rest W)) (r : rerun W R x = D.bind (rerun W R'))
    (hf : ∀ z, (W.ask o x.2).Mem z → full (vals o z.1 v) R = full (vals o z.1 v) R') :
    (skip o v R + skip o v R' * (W.ask o x.2).size = D.size * skip o v R' + skip o v R * (W.ask o x.2).size) ∧
      D.size ≤ (W.ask o x.2).size ∧ ∀ y, D.Mem y → Kn W (!o) v y.2 := by
  have c' : (W.ask o x.2).map (fun z => (x.1, v, z.1)) = D.bind fun y => (rest W y).map (tri o) := by
    rw [← rest_tri hx, c]; exact bind_bind ..
  have hv : ∀ y, D.Mem y → Kn W (!o) v y.2 := by
    intro y hy
    obtain ⟨u, hu⟩ := hD y hy
    obtain ⟨z, hz⟩ := (W.ask o y.2).exists_mem
    have : ((W.ask o x.2).map fun z => (x.1, v, z.1)).Mem (y.1, u, z.1) := by
      rw [c']
      exact mem_bind.mpr ⟨y, hy, by rw [rest_tri hu]; exact mem_map.mpr ⟨z, hz, rfl⟩⟩
    obtain ⟨_, _, e⟩ := mem_map.mp this
    injection e with _ e
    injection e with e
    rw [← e]; exact hu
  have sums : ∀ f : Bool → Nat,
      ((W.ask o x.2).sum fun z => f z.1) = D.sum fun y => (W.ask o y.2).sum fun z => f z.1 := by
    intro f
    have := congrArg (sum fun q => f q.2.2) c'
    rw [sum_map, sum_bind] at this
    refine this.trans (sum_congr fun y hy => ?_)
    rw [rest_tri (hv y hy), sum_map]
  have n : (run W R x.2).size = D.sum fun y => (run W R' y.2).size := by
    have := congrArg size r
    unfold size at this
    rw [sum_bind] at this
    exact size_rerun.symm.trans (this.trans (sum_congr fun _ _ => size_rerun))
  have a := size_run (P := R) hx
  have add : ∀ f g : Bool × S → Nat, (D.sum fun y => f y + g y) = D.sum f + D.sum g := by
    intro f g
    clear c r hD c' hv sums n
    induction D with
    | leaf _ => rfl
    | node _ _ _ h₁ h₂ =>
      show _ + _ = (_ + _) + (_ + _)
      rw [h₁, h₂]; exact Nat.add_add_add_comm ..
  have mul : ∀ (k : Nat) (f : Bool × S → Nat), (D.sum fun y => k * f y) = k * D.sum f := by
    intro k f
    clear c r hD c' hv sums n add
    induction D with
    | leaf _ => rfl
    | node _ _ _ h₁ h₂ =>
      show _ + _ = k * (_ + _)
      rw [h₁, h₂, Nat.mul_add]
  have const : (D.sum fun _ => skip o v R') = D.size * skip o v R' := by
    rw [Nat.mul_comm]
    refine Eq.trans ?_ (mul (skip o v R') fun _ => 1)
    exact sum_congr fun _ _ => (Nat.mul_one _).symm
  have b : (D.sum fun y => (run W R' y.2).size + skip o v R' * (W.ask o y.2).size) =
      D.sum fun y => skip o v R' + (W.ask o y.2).sum fun z => full (vals o z.1 v) R' :=
    sum_congr fun y hy => size_run (hv y hy)
  rw [add, add, mul, const, ← n, ← sums fun w => full (vals o w v) R', show (D.sum fun y => (W.ask o y.2).size) =
    (W.ask o x.2).size from (sums fun _ => 1).symm, ← sum_congr hf] at b
  refine ⟨mul_split a b, ?_, hv⟩
  rw [show (W.ask o x.2).size = _ from sums fun _ => 1]
  exact sum_le fun _ _ => size_pos _

/-- The numbers of runs of the two pieces that know both fields. -/
theorem full_same (hR : Loc W s R R' R R') {o : Bool} {t z : Bool × S} (ht : (W.ask (!o) s).Mem t)
    (hz : (W.ask o t.2).Mem z) : full (vals o z.1 t.1) R = full (vals o z.1 t.1) R' := by
  have k := vals_kn ((kn_of_mem ht).keep hz) (kn_of_mem hz)
  refine (size_full k).symm.trans (Eq.trans ?_ (size_full k))
  cases o
  · exact size_res (hR.twoone t ht z hz)
  · exact size_res (hR.onetwo t ht z hz)

/-- With `x₁` known, one part can't end while the other one goes on. -/
theorem stop₁ (hR : Loc W s R R' R R') (h : Loc W s R R' P P') {x : Bool × S} (hx : (run W P s).Mem x)
    (kx : Knows W false x.2) {D : Tr (Bool × S)} (hD : ∀ y, D.Mem y → Knows W false y.2)
    (c : rest W x = D.bind (rest W)) (r : rerun W R x = D.bind (rerun W R')) : D.size ≤ 1 := by
  obtain ⟨v, kx⟩ := kx
  by_cases hn : Knows W true x.2
  · have : D.size ≤ (rest W x).size := by
      rw [c, show (D.bind (rest W)).size = _ from sum_bind _ _ _]
      exact sum_le fun _ _ => size_pos _
    refine Nat.le_trans this (Nat.le_of_eq ?_)
    rw [← size_map (tri true), rest_tri (o := true) kx, size_map, hn.size]
  obtain ⟨mx, hs⟩ := skip_known (l := true) hx hn kx
  have hf : ∀ z, (W.ask true x.2).Mem z → full (vals true z.1 v) R = full (vals true z.1 v) R' :=
    fun z hz => full_same hR (o := true) mx hz
  obtain ⟨e, _, _⟩ := stop (o := true) kx hD c r hf
  have a := size_run (l := true) (P := R) kx
  have b := size_run (l := true) (P := R') kx
  have n : (run W R x.2).size = (run W R' x.2).size := (hR.one _ mx).sum fun _ _ _ _ _ => rfl
  rw [n, sum_congr hf] at a
  have two := two_of_not hn
  have hs := Nat.le_trans hs (h.sk true v)
  revert e a b two hs
  generalize skip true v R = U
  generalize skip true v R' = U'
  generalize (W.ask true x.2).size = χ
  intro e a b two hs
  obtain ⟨k, rfl⟩ : ∃ k, χ = k + 2 := ⟨χ - 2, by omega⟩
  have eU : U = U' := by
    rcases Nat.lt_trichotomy U U' with i | i | i
    · have : (U + 1) * (k + 1) ≤ U' * (k + 1) := Nat.mul_le_mul_right (k + 1) i
      have e₁ : U * (k + 2) = U * (k + 1) + U := Nat.mul_succ ..
      have e₂ : U' * (k + 2) = U' * (k + 1) + U' := Nat.mul_succ ..
      have e₃ : (U + 1) * (k + 1) = U * (k + 1) + (k + 1) := Nat.succ_mul ..
      omega
    · exact i
    · have : (U' + 1) * (k + 1) ≤ U * (k + 1) := Nat.mul_le_mul_right (k + 1) i
      have e₁ : U * (k + 2) = U * (k + 1) + U := Nat.mul_succ ..
      have e₂ : U' * (k + 2) = U' * (k + 1) + U' := Nat.mul_succ ..
      have e₃ : (U' + 1) * (k + 1) = U' * (k + 1) + (k + 1) := Nat.succ_mul ..
      omega
  subst eU
  by_cases i : D.size ≤ 1
  · exact i
  · have := Nat.mul_le_mul_right U (Nat.lt_of_not_le i)
    have : 2 * U = U + U := Nat.two_mul U
    omega

/-- With `x₂` known, the part that ends first has fewer own runs without `x₁`. -/
theorem stop₂ (hR : Loc W s R R' R R') (h : Loc W s R R' P P') {x : Bool × S} (hx : (run W P s).Mem x)
    {w : Bool} (kx : Kn W true w x.2) {D : Tr (Bool × S)} (hD : ∀ y, D.Mem y → Knows W true y.2)
    (c : rest W x = D.bind (rest W)) (r : rerun W R x = D.bind (rerun W R')) (two : 2 ≤ D.size) :
    skip false w R < skip false w R' ∧ ∀ y, D.Mem y → Kn W true w y.2 := by
  by_cases hn : Knows W false x.2
  · have : D.size ≤ ((rest W x).map (tri false)).size := by
      rw [c, size_map, show (D.bind (rest W)).size = _ from sum_bind _ _ _]
      exact sum_le fun _ _ => size_pos _
    rw [rest_tri (o := false) kx, size_map, hn.size] at this
    exact absurd (Nat.le_trans two this) (by decide)
  obtain ⟨mx, hs⟩ := skip_known (l := false) hx hn kx
  obtain ⟨e, le, hv⟩ := stop (o := false) kx hD c r fun z hz => full_same hR (o := false) mx hz
  refine ⟨?_, hv⟩
  have hs := Nat.le_trans hs (h.sk false w)
  revert e le hs two
  generalize skip false w R = U
  generalize skip false w R' = U'
  generalize (W.ask false x.2).size = χ
  generalize D.size = m
  intro e le two hs
  refine Nat.lt_of_not_le fun i => ?_
  obtain ⟨k, rfl⟩ : ∃ k, χ = m + k := ⟨χ - m, by omega⟩
  have e₁ := Nat.mul_add U m k
  have e₂ := Nat.mul_add U' m k
  have e₃ := Nat.mul_comm U' m
  have a := Nat.mul_le_mul_right k i
  have b : U * 2 ≤ U * m := Nat.mul_le_mul_left U ‹2 ≤ m›
  omega

/-! ## Comparing the results from the start -/

/-- Two trees of runs that agree, but for ends on one side where the other side goes on. -/
def Par (W : World S) (U U' : Bool → Nat) : Tr (Bool × S) → Tr (Bool × S) → Prop
  | .leaf x, .leaf x' => Like₂ W x x'
  | .node p l r, .node q l' r' => p = q ∧ Par W U U' l l' ∧ Par W U U' r r'
  | .leaf x, D => ∃ w, U w < U' w ∧ Kn W true w x.2 ∧ ∀ y, D.Mem y → Kn W true w y.2
  | D, .leaf x => ∃ w, U' w < U w ∧ Kn W true w x.2 ∧ ∀ y, D.Mem y → Kn W true w y.2

theorem par_of_rel {U U' : Bool → Nat} : ∀ {t u : Tr (Bool × S)}, Rel (Like₂ W) t u → Par W U U' t u
  | .leaf _, .leaf _, h => h
  | .leaf _, .node _ _ _, h => h.elim
  | .node _ _ _, .leaf _, h => h.elim
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e, par_of_rel h₁, par_of_rel h₂⟩

/-- The value that the two ends have, and what is left of the open field. -/
theorem rest_leaf {o : Bool} {x x' : Bool × S} (h : rest W x = rest W x') (k : Knows W (!o) x.2)
    (k' : Knows W (!o) x'.2) : x.1 = x'.1 ∧ (∃ v, Kn W (!o) v x.2 ∧ Kn W (!o) v x'.2) ∧
      res (W.ask o x.2) = res (W.ask o x'.2) := by
  obtain ⟨v, k⟩ := k
  obtain ⟨v', k'⟩ := k'
  have e := congrArg (Tr.map (tri o)) h
  rw [rest_tri k, rest_tri k'] at e
  have r := rel_map e
  obtain ⟨z, hz⟩ := (W.ask o x.2).exists_mem
  obtain ⟨_, _, e'⟩ := r.partner hz
  injection e' with e₁ e₂
  injection e₂ with e₂
  subst e₂
  refine ⟨e₁, ⟨v, k, k'⟩, r.bind fun _ _ _ _ e => ?_⟩
  injection e with _ e
  injection e with _ e
  exact congrArg _ e

theorem par₁ (hR : Loc W s R R' R R') (h : Loc W s R R' P P') {U U' : Bool → Nat} : ∀ {D D' : Tr (Bool × S)},
    (∀ x, D.Mem x → (run W P s).Mem x ∧ Knows W false x.2) → (∀ x, D'.Mem x → (run W P' s).Mem x ∧ Knows W false x.2) →
    D.bind (rest W) = D'.bind (rest W) → D.bind (rerun W R) = D'.bind (rerun W R') → Par W U U' D D'
  | .leaf x, .leaf x', k, k', c, _ => by
    obtain ⟨e, _, e'⟩ := rest_leaf (o := true) c (k x rfl).2 (k' x' rfl).2
    exact ⟨e, e'⟩
  | .leaf x, .node p l r, k, k', c, r' =>
    absurd (stop₁ hR h (k x rfl).1 (k x rfl).2 (fun y hy => (k' y hy).2) c r') (Nat.not_le_of_lt (size_node p l r))
  | .node p l r, .leaf x, k, k', c, r' =>
    absurd (stop₁ hR.symm h.symm (k' x rfl).1 (k' x rfl).2 (fun y hy => (k y hy).2) c.symm r'.symm)
      (Nat.not_le_of_lt (size_node p l r))
  | .node _ _ _, .node _ _ _, k, k', c, r' => by
    injection c with e c₁ c₂
    injection r' with _ r₁ r₂
    exact ⟨e, par₁ hR h (fun x hx => k x (.inl hx)) (fun x hx => k' x (.inl hx)) c₁ r₁,
      par₁ hR h (fun x hx => k x (.inr hx)) (fun x hx => k' x (.inr hx)) c₂ r₂⟩

theorem par₂ (hR : Loc W s R R' R R') (h : Loc W s R R' P P') : ∀ {D D' : Tr (Bool × S)},
    (∀ x, D.Mem x → (run W P s).Mem x ∧ Knows W true x.2) → (∀ x, D'.Mem x → (run W P' s).Mem x ∧ Knows W true x.2) →
    D.bind (rest W) = D'.bind (rest W) → D.bind (rerun W R) = D'.bind (rerun W R') →
    Par W (skip false · R) (skip false · R') D D'
  | .leaf x, .leaf x', k, k', c, _ => by
    obtain ⟨e, ⟨v, a, b⟩, _⟩ := rest_leaf (o := false) c (k x rfl).2 (k' x' rfl).2
    refine ⟨e, ?_⟩
    rw [show W.ask true x.2 = _ from a, show W.ask true x'.2 = _ from b]
    rfl
  | .leaf x, .node p l r, k, k', c, r' => by
    obtain ⟨w, kx⟩ := (k x rfl).2
    obtain ⟨i, e⟩ := stop₂ hR h (k x rfl).1 kx (fun y hy => (k' y hy).2) c r' (size_node p l r)
    exact ⟨w, i, kx, e⟩
  | .node p l r, .leaf x, k, k', c, r' => by
    obtain ⟨w, kx⟩ := (k' x rfl).2
    obtain ⟨i, e⟩ := stop₂ hR.symm h.symm (k' x rfl).1 kx (fun y hy => (k y hy).2) c.symm r'.symm (size_node p l r)
    exact ⟨w, i, kx, e⟩
  | .node _ _ _, .node _ _ _, k, k', c, r' => by
    injection c with e c₁ c₂
    injection r' with _ r₁ r₂
    exact ⟨e, par₂ hR h (fun x hx => k x (.inl hx)) (fun x hx => k' x (.inl hx)) c₁ r₁,
      par₂ hR h (fun x hx => k x (.inr hx)) (fun x hx => k' x (.inr hx)) c₂ r₂⟩

/-- A part that begins with a field always reads it. -/
theorem asks (l : Bool) (P Q : Pc) (t : S) (x : Bool × S) (hx : (run W (.ask l P Q) t).Mem x) : Knows W l x.2 := by
  obtain ⟨y, hy, hx⟩ := mem_ask.mp hx
  exact ⟨_, (kn_of_mem hy).run hx⟩

theorem not_done {b : Bool} {p : Option Nat} {A B : Pc} (h : Loc W s R R' (.done b) (.toss p A B)) : False := by
  obtain ⟨t, ht⟩ := (W.ask false s).exists_mem
  exact h.one t ht

theorem both_done {b b' : Bool} (h : Loc W s R R' (.done b) (.done b')) : b = b' := by
  obtain ⟨t, ht⟩ := (W.ask false s).exists_mem
  exact (h.one t ht).1

/-- **The trees of the two pieces from the start**, up to ends of one side where the other side goes on. -/
theorem par (hs : Leaves W s) (hR : Loc W s R R' R R') : ∀ {P P' : Pc}, Loc W s R R' P P' →
    Par W (skip false · R) (skip false · R') (run W P s) (run W P' s) := by
  have first : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ x, (run W P s).Mem x → Knows W false x.2) →
      Par W (skip false · R) (skip false · R') (run W P s) (run W P' s) := fun h k =>
    par₁ hR h (fun x hx => ⟨hx, k x hx⟩) (fun x hx => ⟨hx, know₁ hR h k x hx⟩) h.rests h.reruns
  have first' : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ x, (run W P' s).Mem x → Knows W false x.2) →
      Par W (skip false · R) (skip false · R') (run W P s) (run W P' s) := fun h k =>
    first h (know₁ hR.symm h.symm k)
  have other : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ t x, (run W P t).Mem x → Knows W true x.2) →
      Par W (skip false · R) (skip false · R') (run W P s) (run W P' s) := fun h k =>
    par₂ hR h (fun x hx => ⟨hx, k s x hx⟩) (fun x hx => ⟨hx, know₂ hs h k x hx⟩) h.rests h.reruns
  have other' : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ t x, (run W P' t).Mem x → Knows W true x.2) →
      Par W (skip false · R) (skip false · R') (run W P s) (run W P' s) := fun h k =>
    par₂ hR h (fun x hx => ⟨hx, know₂ hs h.symm k x hx⟩) (fun x hx => ⟨hx, k s x hx⟩) h.rests h.reruns
  intro P
  induction P with
  | done b =>
    intro P' h
    match P', h with
    | .done _, h => exact ⟨both_done h, rfl⟩
    | .toss _ _ _, h => exact (not_done h).elim
    | .ask false A B, h => exact first' h (asks false A B s)
    | .ask true A B, h => exact other' h (asks true A B)
  | toss p A B hA hB =>
    intro P' h
    match P', h with
    | .done _, h => exact (not_done h.symm).elim
    | .toss _ _ _, h => exact ⟨h.toss.1, hA h.toss.2.1, hB h.toss.2.2⟩
    | .ask false A B, h => exact first' h (asks false A B s)
    | .ask true A B, h => exact other' h (asks true A B)
  | ask l A B _ _ =>
    intro P' h
    cases l
    · exact first h (asks false A B s)
    · exact other h (asks true A B)

/-- The number of ends with the value `w` of `x₂`, read afterwards. -/
def cnt (W : World S) (w : Bool) (x : Bool × S) : Nat := (W.ask true x.2).sum fun z => cond (z.1 == w) 1 0

theorem cnt_kn {w : Bool} {x : Bool × S} (h : Kn W true w x.2) : cnt W w x = 1 := by
  unfold cnt; rw [h.sum]; cases w <;> rfl

theorem cnt_like {w : Bool} {x x' : Bool × S} (h : Like₂ W x x') : cnt W w x = cnt W w x' :=
  (rel_map h.2).sum fun _ _ _ _ e => by rw [e]

theorem cnt_other {w v : Bool} {x : Bool × S} (h : Kn W true v x.2) (n : ¬ v = w) : cnt W w x = 0 := by
  unfold cnt; rw [h.sum]; revert n; cases v <;> cases w <;> first | exact fun _ => rfl | exact fun n => (n rfl).elim

theorem zero_sum {β : Type} {f : β → Nat} : ∀ {D : Tr β}, (∀ x, D.Mem x → f x = 0) → D.sum f = 0
  | .leaf _, h => h _ rfl
  | .node _ _ _, h => both₂ (· + ·) (zero_sum fun x hx => h x (.inl hx)) (zero_sum fun x hx => h x (.inr hx))

/-- **The side with fewer own runs without `x₁` has fewer ends.** -/
theorem par_le {U U' : Bool → Nat} {w : Bool} (i : U w ≤ U' w) : ∀ {D D' : Tr (Bool × S)}, Par W U U' D D' →
    D.sum (cnt W w) ≤ D'.sum (cnt W w)
  | .leaf _, .leaf _, h => Nat.le_of_eq (cnt_like h)
  | .node _ _ _, .node _ _ _, ⟨_, h₁, h₂⟩ => Nat.add_le_add (par_le i h₁) (par_le i h₂)
  | .leaf x, .node p l r, ⟨v, _, kx, ky⟩ => by
    show cnt W w x ≤ _
    by_cases e : v = w
    · subst e
      rw [cnt_kn kx, sum_congr (g := fun _ => 1) fun y hy => cnt_kn (ky y hy)]
      exact size_pos _
    · rw [cnt_other kx e]; exact Nat.zero_le _
  | .node p l r, .leaf x, ⟨v, j, _, ky⟩ => by
    have e : ¬ v = w := fun e => by subst e; omega
    rw [zero_sum fun y hy => cnt_other (ky y hy) e]
    exact Nat.zero_le _

theorem Par.symm {U U' : Bool → Nat} : ∀ {D D' : Tr (Bool × S)}, Par W U U' D D' → Par W U' U D' D
  | .leaf _, .leaf _, h => ⟨h.1.symm, h.2.symm⟩
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e.symm, h₁.symm, h₂.symm⟩
  | .leaf _, .node _ _ _, h => h
  | .node _ _ _, .leaf _, h => h

/-- **If the numbers of ends are the same for each value, no side ends first.** -/
theorem rel_of_par {U U' : Bool → Nat} : ∀ {D D' : Tr (Bool × S)}, Par W U U' D D' →
    (∀ w, D.sum (cnt W w) = D'.sum (cnt W w)) → Rel (Like₂ W) D D'
  | .leaf _, .leaf _, h, _ => h
  | .node _ l r, .node _ l' r', ⟨e, h₁, h₂⟩, n => by
    have split : ∀ w, l.sum (cnt W w) = l'.sum (cnt W w) ∧ r.sum (cnt W w) = r'.sum (cnt W w) := fun w => by
      have := n w
      change l.sum _ + r.sum _ = l'.sum _ + r'.sum _ at this
      rcases Nat.le_total (U w) (U' w) with i | i
      · have a := par_le i h₁
        have b := par_le i h₂
        exact ⟨by omega, by omega⟩
      · have a := par_le i h₁.symm
        have b := par_le i h₂.symm
        exact ⟨by omega, by omega⟩
    exact ⟨e, rel_of_par h₁ fun w => (split w).1, rel_of_par h₂ fun w => (split w).2⟩
  | .leaf x, .node p l r, ⟨w, _, kx, ky⟩, n => by
    have := n w
    rw [show (Tr.leaf x).sum (cnt W w) = 1 from cnt_kn kx,
      sum_congr (g := fun _ => 1) fun y hy => cnt_kn (ky y hy)] at this
    exact absurd (size_node p l r) (by rw [show size _ = _ from this.symm]; decide)
  | .node p l r, .leaf x, ⟨w, _, kx, ky⟩, n => by
    have := n w
    rw [show (Tr.leaf x).sum (cnt W w) = 1 from cnt_kn kx,
      sum_congr (g := fun _ => 1) fun y hy => cnt_kn (ky y hy)] at this
    exact absurd (size_node p l r) (by rw [show size _ = _ from this]; decide)

/-- The number of ends with `w`, from the starts after `x₂`. -/
theorem cnt_swap (w : Bool) (R : Pc) : ((run W R s).sum (cnt W w)) =
    (W.ask true s).sum fun t => cond (t.1 == w) (run W R t.2).size 0 := by
  have hF : ByValue W fun s => (W.ask true s).sum fun z => cond (z.1 == w) 1 0 := fun _ h₂ _ h₂' => by
    show Tr.sum _ _ = Tr.sum _ _
    rw [h₂.sum, h₂'.sum]
  have a := run_swap (P := R) (l := true) (s := s) hF
  refine Eq.trans (sum_congr fun x _ => sum_congr fun z hz => ?_) (a.symm.trans (sum_congr fun t ht => ?_))
  · exact ((kn_of_mem hz).sum (f := fun z => cond (z.1 == w) 1 0)).symm
  · refine (sum_congr fun x hx => ((kn_of_mem ht).run hx).sum (f := fun z => cond (z.1 == w) 1 0)).trans ?_
    show Tr.sum (fun _ => cond (t.1 == w) 1 0) _ = _
    cases t.1 == w
    · exact zero_sum fun _ _ => rfl
    · rfl

/-- The side with fewer own runs without `x₁` has at least as many ends. -/
theorem cnt_ge (hR : Loc W s R R' R R') {w : Bool} (i : skip false w R ≤ skip false w R') :
    (run W R' s).sum (cnt W w) ≤ (run W R s).sum (cnt W w) := by
  rw [cnt_swap, cnt_swap]
  refine sum_le fun t ht => ?_
  by_cases e : t.1 = w
  · subst e
    rw [show (t.1 == t.1) = true from beq_self_eq_true _]
    show (run W R' t.2).size ≤ (run W R t.2).size
    have a := size_run (l := false) (P := R) (kn_of_mem ht)
    have b := size_run (l := false) (P := R') (kn_of_mem ht)
    rw [← sum_congr fun z hz => full_same hR (o := false) ht hz] at b
    have p := size_pos (W.ask false t.2)
    revert a b p i
    generalize skip false t.1 R = U
    generalize skip false t.1 R' = U'
    generalize (W.ask false t.2).size = χ
    intro i a b p
    obtain ⟨k, rfl⟩ : ∃ k, χ = k + 1 := ⟨χ - 1, by omega⟩
    rw [Nat.mul_succ] at a b
    have := Nat.mul_le_mul_right k i
    omega
  · rw [show (t.1 == w) = false from beq_false_of_ne e]
    exact Nat.le_refl 0

/-- **`y` agrees**, with the same of `x₂` after it. -/
theorem result (hs : Leaves W s) (hR : Loc W s R R' R R') : Rel (Like₂ W) (run W R s) (run W R' s) := by
  have p := par hs hR hR
  refine rel_of_par p fun w => ?_
  rcases Nat.le_total (skip false w R) (skip false w R') with i | i
  · exact Nat.le_antisymm (par_le i p) (cnt_ge hR i)
  · exact Nat.le_antisymm (cnt_ge hR.symm i) (par_le i p.symm)

/-! ## The result after `x₂` -/

/-- An end of `y` that is also a start after `x₂`. -/
theorem meets (hs : Leaves W s) (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask true s).Mem t) {b : Bool}
    (hb : (run W R s).Mem (b, t.2)) : res (run W R t.2) = res (run W R' t.2) := by
  have r := result hs hR
  obtain ⟨x', _, ⟨e, c⟩, d⟩ := ((r.and (r.below hR.rests)).and (r.below hR.reruns)).partner hb
  have k : Kn W true t.1 t.2 := kn_of_mem ht
  have k' : Knows W true x'.2 := knows_of_size (Nat.le_of_eq ((size_res e.2).symm.trans (Knows.size ⟨_, k⟩)))
  obtain ⟨_, ⟨v, a, a'⟩, f⟩ := rest_leaf (o := false) c ⟨_, k⟩ k'
  cases k.unique a
  exact (rerun_res d).2.trans (alike (l := false) a' k f.symm)

theorem meets_symm (hs : Leaves W s) (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask true s).Mem t) {b : Bool}
    (hb : (run W R' s).Mem (b, t.2)) : res (run W R t.2) = res (run W R' t.2) := (meets hs hR.symm ht hb).symm

/-- A run from `t` that leaves `x₁` open is there from the start as well. -/
theorem stay {t x : Bool × S} (ht : (W.ask true s).Mem t) (hx : (run W P t.2).Mem x) (hn : ¬ Knows W false x.2) :
    (∃ b, (run W P s).Mem (b, t.2) ∨ (run W P s).Mem (b, s)) ∧ ¬ Knows W false t.2 ∧ ¬ Knows W false s := by
  have k : Kn W true t.1 t.2 := kn_of_mem ht
  have n : ¬ Knows W false t.2 := fun h => hn (h.run hx)
  exact ⟨start_of_skip (l := false) ht (skip_known (l := false) hx hn (k.run hx)).2, n, fun h => n (h.keep ht)⟩

theorem second_known {t : Bool × S} (h : seen W P [.res, .fld false] t.2 = seen W P' [.res, .fld false] t.2)
    (k : ∀ x, (run W P t.2).Mem x → Knows W false x.2) (k' : ∀ x, (run W P' t.2).Mem x → Knows W false x.2) :
    res (run W P t.2) = res (run W P' t.2) := by
  have go : ∀ {Q : Pc}, (∀ x, (run W Q t.2).Mem x → Knows W false x.2) →
      (seen W Q [.res, .fld false] t.2).map (fun L => match L with | b :: _ => b | [] => false) =
        res (run W Q t.2) := by
    intro Q k
    refine (bind_bind _ _ _).trans (bind_congr fun x hx => ?_)
    obtain ⟨v, e⟩ := k x hx
    show (((W.ask false x.2).bind _).bind _).bind _ = _
    rw [show W.ask false x.2 = _ from e]
    rfl
  rw [← go k, h, go k']

/-- If one part always reads `x₁`, the results after `x₂` agree. -/
theorem after_first (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask true s).Mem t) (h : Loc W s R R' P P')
    (k : ∀ t x, (run W P t).Mem x → Knows W false x.2) : res (run W P t.2) = res (run W P' t.2) := by
  refine second_known (h.two t ht) (k _) fun x hx => ?_
  by_cases hn : Knows W false x.2
  · exact hn
  obtain ⟨⟨b, hb⟩, n, n'⟩ := stay ht hx hn
  have := know₁ hR h (k s)
  exact hb.elim (fun hb => (n (this (b, t.2) hb)).elim) fun hb => (n' (this (b, s) hb)).elim

/-- If one part always reads `x₂`, the results of the whole pieces after `x₂` agree, or those of the parts. -/
theorem after_other (hs : Leaves W s) (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask true s).Mem t)
    (h : Loc W s R R' P P') (k : ∀ t x, (run W P t).Mem x → Knows W true x.2) :
    res (run W R t.2) = res (run W R' t.2) ∨ res (run W P t.2) = res (run W P' t.2) := by
  have there : ∀ {Q : Pc}, (∀ x, (run W Q s).Mem x → Knows W true x.2) →
      (∃ b, (run W Q s).Mem (b, t.2) ∨ (run W Q s).Mem (b, s)) → ∃ b, (run W Q s).Mem (b, t.2) := by
    rintro Q k ⟨b, hb | hb⟩
    · exact ⟨b, hb⟩
    · obtain ⟨v, e⟩ := k _ hb
      cases Kn.only e ht
      exact ⟨b, hb⟩
  rcases all_or (fun x => Knows W false x.2) (run W P t.2) with a | ⟨x, hx, hn⟩
  · rcases all_or (fun x => Knows W false x.2) (run W P' t.2) with a' | ⟨x, hx, hn⟩
    · exact .inr (second_known (h.two t ht) a a')
    · obtain ⟨b, hb⟩ := there (know₂ hs h k) (stay ht hx hn).1
      exact .inl (meets_symm hs hR ht (h.sub' hb))
  · obtain ⟨b, hb⟩ := there (k s) (stay ht hx hn).1
    exact .inl (meets hs hR ht (h.sub hb))

/-- **After `x₂`**: the results of the whole pieces agree, or those of the parts. For the whole pieces both say `2y`. -/
theorem after₂ (hs : Leaves W s) (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask true s).Mem t) :
    ∀ {P P' : Pc}, Loc W s R R' P P' →
      res (run W R t.2) = res (run W R' t.2) ∨ res (run W P t.2) = res (run W P' t.2) := by
  have flip : ∀ {a b c d : Tr Bool}, a = b ∨ c = d → b = a ∨ d = c := fun h => h.imp Eq.symm Eq.symm
  intro P
  induction P with
  | done b =>
    intro P' h
    match P', h with
    | .done _, h => exact .inr (congrArg Tr.leaf (both_done h))
    | .toss _ _ _, h => exact (not_done h).elim
    | .ask false A B, h => exact .inr (after_first hR.symm ht h.symm (asks false A B)).symm
    | .ask true A B, h => exact flip (after_other hs hR.symm ht h.symm (asks true A B))
  | toss p A B hA hB =>
    intro P' h
    match P', h with
    | .done _, h => exact (not_done h.symm).elim
    | .toss _ _ _, h =>
      rcases hA h.toss.2.1 with a | a
      · exact .inl a
      rcases hB h.toss.2.2 with b | b
      · exact .inl b
      · refine .inr ?_
        show Tr.node _ _ _ = Tr.node _ _ _
        rw [h.toss.1]
        exact both₂ _ a b
    | .ask false A B, h => exact .inr (after_first hR.symm ht h.symm (asks false A B)).symm
    | .ask true A B, h => exact flip (after_other hs hR.symm ht h.symm (asks true A B))
  | ask l A B _ _ =>
    intro P' h
    cases l
    · exact .inr (after_first hR ht h (asks false A B))
    · exact after_other hs hR ht h (asks true A B)

/-! ## The nine tests -/

/-- **Values that the two fields have in one order**, they have in the other one. -/
theorem other_order {t u : Bool × S} (ht : (W.ask false s).Mem t) (hu : (W.ask true t.2).Mem u) :
    ∃ t', (W.ask true s).Mem t' ∧ ∃ u', (W.ask false t'.2).Mem u' ∧ Kn W false t.1 u'.2 ∧ Kn W true u.1 u'.2 := by
  let F : S → Nat := fun s => (W.ask false s).sum fun a => (W.ask true s).sum fun b =>
    cond (a.1 == t.1) (cond (b.1 == u.1) 1 0) 0
  have at_ : ∀ {v w s}, Kn W false v s → Kn W true w s → F s = cond (v == t.1) (cond (w == u.1) 1 0) 0 :=
    fun {v w s} h h' => by
      show Tr.sum _ _ = _
      rw [h.sum, h'.sum]
  have e := W.swap false s F fun h₁ h₂ h₁' h₂' => (at_ h₁ h₂).trans (at_ h₁' h₂').symm
  have pos : ∀ {β : Type} {f : β → Nat} {D : Tr β} {x : β}, D.Mem x → f x ≤ D.sum f := by
    intro β f D x hx
    induction D with
    | leaf _ => cases hx; exact Nat.le_refl _
    | node _ _ _ h₁ h₂ =>
      exact hx.elim (fun hx => Nat.le_trans (h₁ hx) (Nat.le_add_right ..))
        fun hx => Nat.le_trans (h₂ hx) (Nat.le_add_left ..)
  have one : 1 ≤ (W.ask false s).sum fun x => (W.ask (!false) x.2).sum fun y => F y.2 := by
    refine Nat.le_trans (Nat.le_trans ?_ (pos (f := fun y => F y.2) hu))
      (pos (f := fun x => (W.ask true x.2).sum fun y => F y.2) ht)
    show 1 ≤ F u.2
    rw [at_ ((kn_of_mem ht).keep hu) (kn_of_mem hu), beq_self_eq_true, beq_self_eq_true]
    exact Nat.le_refl 1
  rw [e] at one
  have find : ∀ {β : Type} {f : β → Nat} {D : Tr β}, 1 ≤ D.sum f → ∃ x, D.Mem x ∧ 1 ≤ f x := by
    intro β f D h
    rcases all_or (fun x => f x = 0) D with a | ⟨x, hx, n⟩
    · rw [zero_sum a] at h; exact absurd h (by decide)
    · exact ⟨x, hx, Nat.pos_of_ne_zero n⟩
  obtain ⟨t', ht', i⟩ := find one
  obtain ⟨u', hu', i⟩ := find i
  have k₁ : Kn W false u'.1 u'.2 := kn_of_mem hu'
  have k₂ : Kn W true t'.1 u'.2 := (kn_of_mem ht').keep hu'
  rw [at_ k₁ k₂] at i
  have : u'.1 = t.1 ∧ t'.1 = u.1 := by
    revert i
    cases u'.1 <;> cases t.1 <;> cases t'.1 <;> cases u.1 <;> decide
  exact ⟨t', ht', u', hu', this.1 ▸ k₁, this.2 ▸ k₂⟩

theorem rest_seen (P : Pc) (x : Bool × S) : rest W x = (seen W P [.fld false, .fld true] x.2).map (x.1 :: ·) :=
  congrArg (Tr.map (x.1 :: ·)) (Tr.bind_congr fun z _ => by
    show _ = ((W.ask true z.2).bind fun w => Tr.leaf [w.1]).bind fun L => Tr.leaf (z.1 :: L)
    rw [bind_bind]
    rfl)

theorem twoone_of_nine (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) (t : Bool × S) (ht : (W.ask true s).Mem t)
    (u : Bool × S) (hu : (W.ask false t.2).Mem u) : res (run W R u.2) = res (run W R' u.2) :=
  res_of_seen (after_field (after_field (h [.fld true, .fld false, .res] (by decide)) t ht) u hu)

/-- What the nine tests say about the whole pieces. -/
theorem loc_of_nine (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) : Loc W s R R' R R' where
  sub := id
  sub' := id
  sk _ _ := Nat.le_refl _
  sk' _ _ := Nat.le_refl _
  one t ht := by
    have a := res_of_seen (after_field (h [.fld false, .res] (by decide)) t ht)
    have b : (run W R t.2).bind _ = (run W R' t.2).bind _ :=
      after_field (h [.fld false, .res, .fld true] (by decide)) t ht
    have r := rel_map a
    refine (r.and (r.below b)).imp fun x x' _ _ ⟨e, c⟩ => ⟨e, ?_⟩
    have c : (seen W R [.fld true] x.2).map (x.1 :: ·) = (seen W R' [.fld true] x'.2).map (x'.1 :: ·) := c
    rw [e] at c
    exact (rel_map (map_inj cons_inj c)).bind fun _ _ _ _ e => by injection e with e; exact congrArg _ e
  onetwo t ht u hu := by
    obtain ⟨t', ht', u', hu', a, b⟩ := other_order ht hu
    have k := (kn_of_mem ht).keep hu
    have e : (W.ask true u.2).map Prod.fst = (W.ask true u'.2).map Prod.fst := by
      rw [show W.ask true u.2 = _ from kn_of_mem hu, show W.ask true u'.2 = _ from b]
      rfl
    exact (alike (l := true) k a e).trans ((twoone_of_nine h t' ht' u' hu').trans (alike (l := true) k a e).symm)
  twoone := twoone_of_nine h
  two t ht := after_field (h [.fld true, .res, .fld false] (by decide)) t ht
  rests := by
    rw [show rest W = _ from funext fun x => rest_seen R x, h [.res, .fld false, .fld true] (by decide) |> fun e =>
      show (run W R s).bind (fun x => (seen W R [.fld false, .fld true] x.2).map (x.1 :: ·)) = _ from e]
    rfl
  reruns := h [.res, .res] (by decide)

/-- **Nine tests give `y` and `2y`**, if `x₂` is known at the start, or some run of `x₁` leaves a choice in it. -/
theorem nine_give (hs : Leaves W s) (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) :
    seen W R [.res] s = seen W R' [.res] s ∧ seen W R [.fld true, .res] s = seen W R' [.fld true, .res] s := by
  have hR := loc_of_nine h
  have go : ∀ {t}, res (run W R t) = res (run W R' t) → seen W R [.res] t = seen W R' [.res] t := fun e =>
    (rel_map e).bind fun _ _ _ _ e => congrArg (fun b => Tr.leaf [b]) e
  refine ⟨(result hs hR).bind fun _ _ _ _ e => congrArg (fun b => Tr.leaf [b]) e.1, ?_⟩
  exact bind_congr fun t ht => congrArg _ (go ((after₂ hs hR ht hR).elim id id))

end Cleap.Trace.Obs.FieldsEnv.Nine
