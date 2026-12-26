import Cleap.Bridge.M53Mixed

/-!
# Cleap.Bridge.M71Client: a client of the hidden numbers that are put back (step M71, an experiment)

doc/TASK-LEAN-AFTER-726.md M71; doc/reports/REPORT-M71.md. Step M53 leaves a relation about the unknowns that are kept, and gives back a full solution for each of its
points. Two orders that keep the same unknowns have the same relation (`M53Mixed.same_visible`), but not the same solutions. Here is a client that reads the solution, and
the question when it may go from one order to another. **No rule and no table reads this module.**

* `use`: the client. It takes numbers for the kept unknowns and applies a reader to the full solution, or says that there is none.
* `Over`: the solutions of the original rows with given kept numbers. `Settled`: the reader says the same of any two of them.
* `use_same`: **for a settled reader any two outcomes that keep the same unknowns are equal clients**, whatever their orders and ends are.
* `Restorer`, `replace_iff`: **settled is the weakest condition**, if every way to give a solution back is allowed. `settled_iff`: it means that the reader is a function of
  the kept numbers, on solutions.
* `ReadsOnly`, `reads_same`: a reader of some places only. This also compares outcomes that keep different unknowns, such as a chain that stopped early.
* `lift_first`: **the solution that is given back is the first one in the order in which the numbers are put back.** This isn't the least number at each place.
* `lift_least`: but if one solution is least at each place, every order gives that one back.
-/

namespace Cleap.Bridge.M71Client

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Stop
open Cleap.Bridge.M35Chain (without_insertAt)
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale
open Cleap.Bridge.M53Mixed

variable {n : Nat} {rows : List Row} {β : Type}

/-! ## Solutions over a visible point -/

/-- The numbers of `z` at some places. -/
def at_ (ks : List Nat) (z : List Nat) : List Nat := ks.map (at0 z)

/-- **`z` is a solution of the original rows with the numbers `y` at the places `ks`.** -/
def Over (n : Nat) (rows : List Row) (ks y z : List Nat) : Prop := z.length = n ∧ Holds rows z ∧ at_ ks z = y

/-- **The reader says the same of any two solutions with the same kept numbers.** -/
def Settled (n : Nat) (rows : List Row) (ks : List Nat) (P : List Nat → β) : Prop := ∀ y z z', Over n rows ks y z → Over n rows ks y z' → P z = P z'

theorem kept_length (o : Outcome n rows) : o.kept.length = o.size := forget_length o List.length_range

/-- What an outcome gives back is a solution over the point. -/
theorem lift_over (o : Outcome n rows) {y : List Nat} (hy : y.length = o.size) (h : o.Holds y) : Over n rows o.kept y (o.lift y) :=
  let ⟨h1, h2, h3⟩ := lift_solution o hy h
  ⟨h1, h2, by unfold at_; rw [← forget_eq_kept o h1]; exact h3⟩

/-- **Whether there is a solution over the point** is what the outcome says. -/
theorem holds_iff (o : Outcome n rows) {y : List Nat} : (y.length = o.size ∧ o.Holds y) ↔ ∃ z, Over n rows o.kept y z := by
  constructor
  · exact fun ⟨hy, h⟩ => ⟨_, lift_over o hy h⟩
  · rintro ⟨z, h1, h2, h3⟩
    have hl : y.length = o.size := by rw [← h3, ← kept_length o]; exact List.length_map _
    exact ⟨hl, (outcome_iff o hl).mpr ⟨z, h1, h2, (forget_eq_kept o h1).trans h3⟩⟩

/-! ## The client -/

/-- **The client**: numbers for the kept unknowns in, and what the reader says of the full solution out. Nothing comes out where there is no solution. -/
def use (P : List Nat → β) (o : Outcome n rows) (y : List Nat) : Option β := if y.length = o.size ∧ o.Holds y then some (P (o.lift y)) else none

/-- What comes out is about a solution over the point. -/
theorem use_some {P : List Nat → β} {o : Outcome n rows} {y : List Nat} {b : β} (h : use P o y = some b) : ∃ z, Over n rows o.kept y z ∧ P z = b := by
  unfold use at h
  split at h
  · rename_i hy; cases h; exact ⟨_, lift_over o hy.1 hy.2, rfl⟩
  · cases h

/-- **Nothing comes out exactly where no solution has these numbers.** This is so for each reader. -/
theorem use_none {P : List Nat → β} {o : Outcome n rows} {y : List Nat} : use P o y = none ↔ ¬ ∃ z, Over n rows o.kept y z := by
  rw [← holds_iff o]
  unfold use
  constructor
  · intro h hy; rw [ite_eq_left hy] at h; cases h
  · intro h; exact ite_eq_right h

/-- For a settled reader the client says what the reader says of **every** solution over the point. -/
theorem use_every {P : List Nat → β} {o : Outcome n rows} (hP : Settled n rows o.kept P) {y z : List Nat} (hz : Over n rows o.kept y z) : use P o y = some (P z) := by
  have h := (holds_iff o).mpr ⟨z, hz⟩
  unfold use
  rw [ite_eq_left h]
  exact congrArg some (hP y _ _ (lift_over o h.1 h.2) hz)

/-- **One outcome may take the place of another** that keeps the same unknowns, for each settled reader and each point. -/
theorem use_same {P : List Nat → β} {o o' : Outcome n rows} (hk : o.kept = o'.kept) (hP : Settled n rows o.kept P) (y : List Nat) : use P o y = use P o' y := by
  cases h : use P o y with
  | some b =>
    obtain ⟨z, hz, rfl⟩ := use_some h
    exact (use_every (hk ▸ hP) (hk ▸ hz)).symm
  | none => exact (use_none.mpr (hk ▸ use_none.mp h)).symm

/-! ## The weakest condition -/

/-- **Any way to give a solution back**: a function that is right wherever there is a solution. -/
structure Restorer (n : Nat) (rows : List Row) (ks : List Nat) where
  give : List Nat → List Nat
  right : ∀ y, (∃ z, Over n rows ks y z) → Over n rows ks y (give y)

/-- Each outcome is one. -/
def restorer (o : Outcome n rows) : Restorer n rows o.kept :=
  ⟨o.lift, fun _ h => let ⟨hy, hh⟩ := (holds_iff o).mpr h; lift_over o hy hh⟩

/-- The same way, but for one point. -/
def Restorer.change {ks : List Nat} (r : Restorer n rows ks) (y z : List Nat) (hz : Over n rows ks y z) : Restorer n rows ks where
  give x := if x = y then z else r.give x
  right x h := by
    by_cases e : x = y
    · rw [ite_eq_left e, e]; exact hz
    · rw [ite_eq_right e]; exact r.right x h

/-- **Settled is exactly what is needed**, if any right way to give a solution back may take the place of another. -/
theorem replace_iff {ks : List Nat} (r₀ : Restorer n rows ks) {P : List Nat → β} :
    (∀ (r r' : Restorer n rows ks) (y : List Nat), (∃ z, Over n rows ks y z) → P (r.give y) = P (r'.give y)) ↔ Settled n rows ks P := by
  constructor
  · intro h y z z' hz hz'
    have := h (r₀.change y z hz) (r₀.change y z' hz') y ⟨z, hz⟩
    have e : ∀ x (hx : Over n rows ks y x), (r₀.change y x hx).give y = x := fun x _ => ite_eq_left rfl
    rwa [e, e] at this
  · exact fun hP r r' y hy => hP y _ _ (r.right y hy) (r'.right y hy)

/-- **Settled means: on solutions, the reader is a function of the kept numbers.** -/
theorem settled_iff (o : Outcome n rows) {P : List Nat → β} : Settled n rows o.kept P ↔ ∃ Q : List Nat → β, ∀ z, z.length = n → Holds rows z → P z = Q (at_ o.kept z) := by
  constructor
  · intro hP
    refine ⟨fun y => P (o.lift y), fun z h1 h2 => ?_⟩
    obtain ⟨hy, hh⟩ := (holds_iff o).mpr ⟨z, h1, h2, rfl⟩
    exact hP _ _ _ ⟨h1, h2, rfl⟩ (lift_over o hy hh)
  · rintro ⟨Q, hQ⟩ y z z' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    rw [hQ z h1 h2, hQ z' h1' h2', h3, h3']

/-! ## Readers of some places -/

/-- The reader looks at the numbers at the places `ks` and at nothing else. -/
def ReadsOnly (ks : List Nat) (P : List Nat → β) : Prop := ∀ z z', at_ ks z = at_ ks z' → P z = P z'

/-- A reader of kept places is settled, for all rows. -/
theorem ReadsOnly.settled {ks : List Nat} {P : List Nat → β} (h : ReadsOnly ks P) : Settled n rows ks P :=
  fun _ z z' hz hz' => h z z' (hz.2.2.trans hz'.2.2.symm)

theorem at_mem {ks : List Nat} {z z' : List Nat} : at_ ks z = at_ ks z' ↔ ∀ k ∈ ks, at0 z k = at0 z' k := List.map_inj_left

/-- **Outcomes that keep different unknowns**, such as a whole chain and one that stopped: a reader of places that both keep says the same, if the numbers at these
places are the same. `z` and `z'` are the solutions that are given back. -/
theorem reads_same {ks : List Nat} {P : List Nat → β} (hP : ReadsOnly ks P) {o o' : Outcome n rows} {y y' z z' : List Nat} (hz : Over n rows o.kept y z)
    (hz' : Over n rows o'.kept y' z') (hy : ∀ x x', at_ o.kept x = y → at_ o'.kept x' = y' → at_ ks x = at_ ks x') : P z = P z' :=
  hP z z' (hy z z' hz.2.2 hz'.2.2)

/-- **From a whole chain to one that stopped**: the solution of the first has numbers for all that the second keeps, and the second accepts them. -/
theorem carry (o o' : Outcome n rows) {y : List Nat} (hy : y.length = o.size) (h : o.Holds y) :
    (at_ o'.kept (o.lift y)).length = o'.size ∧ o'.Holds (at_ o'.kept (o.lift y)) :=
  let hz := lift_over o hy h
  (holds_iff o').mpr ⟨_, hz.1, hz.2.1, rfl⟩

/-! ## Which solution is given back -/

/-- The first difference decides, and lists of one length are meant. -/
def First : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ a = b ∧ First as bs

theorem First.append {a b : Nat} : ∀ {as bs : List Nat}, First as bs → as.length = bs.length → (as = bs → a ≤ b) → First (as ++ [a]) (bs ++ [b])
  | [], [], _, _, h => (Nat.lt_or_eq_of_le (h rfl)).imp id fun e => ⟨e, trivial⟩
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => nomatch hl
  | _ :: _, _ :: _, h, hl, hi => h.imp id fun ⟨e, h⟩ => ⟨e, h.append (Nat.succ.inj hl) fun e' => hi (e ▸ e' ▸ rfl)⟩

theorem First.antisymm : ∀ {as bs : List Nat}, First as bs → as.length = bs.length → (∀ j, at0 bs j ≤ at0 as j) → as = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => nomatch hl
  | a :: as, b :: bs, h, hl, hj => by
    have h0 : b ≤ a := hj 0
    rcases h with h | ⟨rfl, h⟩
    · omega
    · rw [h.antisymm (Nat.succ.inj hl) fun j => hj (j + 1)]

variable {m : Nat} {out : List Row}

/-- **The hidden numbers in the order in which they are put back**: the unknown that went last comes first. -/
def hiddenOf : {n m : Nat} → {rows out : List Row} → Chain n rows m out → List Nat → List Nat
  | _, _, _, _, .done, _ => []
  | _, _, _, _, .take i _ _ _ rest, z => hiddenOf rest (without i z) ++ [at0 z i]

theorem hiddenOf_length : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) (z z' : List Nat), (hiddenOf c z).length = (hiddenOf c z').length
  | _, _, _, _, .done, _, _ => rfl
  | _, _, _, _, .take i _ _ _ rest, z, z' => by
    show (hiddenOf rest _ ++ [_]).length = (hiddenOf rest _ ++ [_]).length
    rw [List.length_append, List.length_append, hiddenOf_length rest]; rfl

theorem append_one {a b : Nat} : ∀ {as bs : List Nat}, as.length = bs.length → as ++ [a] = bs ++ [b] → as = bs ∧ a = b
  | [], [], _, h => ⟨rfl, (List.cons.inj h).1⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => nomatch hl
  | _ :: _, _ :: _, hl, h =>
    let ⟨h1, h2⟩ := List.cons.inj h
    let ⟨h3, h4⟩ := append_one (Nat.succ.inj hl) h2
    ⟨h1 ▸ h3 ▸ rfl, h4⟩

/-- The kept and the hidden numbers together are the whole list. -/
theorem same_of_parts : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {z z' : List Nat}, z.length = n → z'.length = n → c.forget z = c.forget z' →
    hiddenOf c z = hiddenOf c z' → z = z'
  | _, _, _, _, .done, _, _, _, _, h, _ => h
  | _, _, _, _, .take i _ ok _ rest, z, z', hl, hl', h, hh => by
    have hi := place_lt ok
    obtain ⟨h1, h2⟩ := append_one (hiddenOf_length rest _ _) hh
    have e := same_of_parts rest (by have := length_without (y := z) (hl ▸ hi); omega) (by have := length_without (y := z') (hl' ▸ hi); omega) h h1
    rw [← insertAt_without (y := z) (hl ▸ hi), ← insertAt_without (y := z') (hl' ▸ hi), h2, e]

theorem at0_put : ∀ {i t : Nat} {y : List Nat}, i ≤ y.length → at0 (insertAt i t y) i = t
  | 0, _, _, _ => rfl
  | i + 1, _, _ :: y, h => at0_put (i := i) (y := y) (Nat.le_of_succ_le_succ h)
  | _ + 1, _, [], h => absurd h (Nat.not_succ_le_zero _)

/-- For a chain: no solution over the point comes before the one that is given back. -/
theorem chain_first : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {y z : List Nat}, y.length = m → z.length = n → Holds out y → Holds rows z →
    First (hiddenOf c (c.lift (c.forget z))) (hiddenOf c z)
  | _, _, _, _, .done, _, _, _, _, _, _ => trivial
  | _, _, _, _, .take i l ok hs rest, y, z, hy, hl, ho, h => by
    have hi := place_lt ok
    have hi' : i < z.length := hl ▸ hi
    have hlw := Nat.succ.inj ((length_without hi').trans hl)
    have hn := (rowsOnly_iff hs _).mp ((takeOutAny_iff ok (without i z)).mpr ⟨at0 z i, by rw [insertAt_without hi']; exact h⟩)
    have ih := chain_first rest hy hlw ho hn
    have hlift := rest.lift_length (rest.forget_length hlw)
    show First (hiddenOf rest (without i (insertAt i (l.witness (rest.lift (rest.forget (without i z)))) (rest.lift (rest.forget (without i z))))) ++
      [at0 (insertAt i (l.witness (rest.lift (rest.forget (without i z)))) (rest.lift (rest.forget (without i z)))) i]) (hiddenOf rest (without i z) ++ [at0 z i])
    rw [without_insertAt (by rw [hlift]; omega), at0_put (by rw [hlift]; omega)]
    refine ih.append (hiddenOf_length rest _ _) fun e => ?_
    have e := same_of_parts rest hlift hlw (rest.forget_lift (rest.forget_length hlw)) e
    rw [e]
    exact (takeOutAny_witness ok ((rowsOnly_iff hs _).mpr hn)).2 _ (by rw [insertAt_without hi']; exact h)

/-- The hidden numbers of an outcome. An unknown that went with a condition on remainders is put back first of all. -/
def hidden (o : Outcome n rows) (z : List Nat) : List Nat := match o.fin with
  | .residual _ i _ _ _ => at0 (o.chain.forget z) i :: hiddenOf o.chain z
  | _ => hiddenOf o.chain z

/-- **No solution over the point comes before the one that is given back**, in the order in which the numbers are put back. So the first number is the least of all,
and each later one is the least **for those before it**. -/
theorem lift_first (o : Outcome n rows) {y z : List Nat} (hz : Over n rows o.kept y z) : First (hidden o (o.lift y)) (hidden o z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  have h3 : o.forget z = y := (forget_eq_kept o h1).trans h3
  subst h3
  obtain ⟨c, e, taken, todo⟩ := o
  have hcl := c.forget_length h1
  have hch := c.forget_holds h1 h2
  cases e with
  | complete | wide | absent => exact chain_first c hcl h1 hch h2
  | residual x i l ok why =>
    have hi : i < (c.forget z).length := hcl.symm ▸ place_lt ok
    have hw := (takeOutAny_iff ok (without i (c.forget z))).mpr ⟨at0 (c.forget z) i, by rw [insertAt_without hi]; exact hch⟩
    obtain ⟨w1, w2⟩ := takeOutAny_witness ok hw
    have hle := w2 (at0 (c.forget z) i) (by rw [insertAt_without hi]; exact hch)
    have hlw := length_without (y := c.forget z) hi
    have hlen : (insertAt i (l.witness (without i (c.forget z))) (without i (c.forget z))).length = _ := (length_insertAt (by omega)).trans (hlw.trans hcl)
    show First (at0 (c.forget (c.lift (insertAt i (l.witness (without i (c.forget z))) (without i (c.forget z))))) i ::
      hiddenOf c (c.lift (insertAt i (l.witness (without i (c.forget z))) (without i (c.forget z))))) (at0 (c.forget z) i :: hiddenOf c z)
    rw [c.forget_lift hlen, at0_put (by omega)]
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact .inl hlt
    · refine .inr ⟨heq, ?_⟩
      rw [heq, insertAt_without hi]
      exact chain_first c hcl h1 hch h2

/-- The kept and the hidden numbers of an outcome are the whole list. -/
theorem same_of_hidden (o : Outcome n rows) {z z' : List Nat} (hl : z.length = n) (hl' : z'.length = n) (hk : at_ o.kept z = at_ o.kept z')
    (hh : hidden o z = hidden o z') : z = z' := by
  have hk : o.forget z = o.forget z' := (forget_eq_kept o hl).trans (hk.trans (forget_eq_kept o hl').symm)
  obtain ⟨c, e, taken, todo⟩ := o
  cases e with
  | complete | wide | absent => exact same_of_parts c hl hl' hk hh
  | residual x i l ok why =>
    have hi := place_lt ok
    obtain ⟨h1, h2⟩ := List.cons.inj hh
    have hk : without i (c.forget z) = without i (c.forget z') := hk
    refine same_of_parts c hl hl' ?_ h2
    rw [← insertAt_without (y := c.forget z) (c.forget_length hl ▸ hi), ← insertAt_without (y := c.forget z') (c.forget_length hl' ▸ hi), h1, hk]

/-! ## Where the order doesn't matter at all -/

/-- **`z` is the least solution over the point at each place at once.** There may be none. -/
def LeastOver (n : Nat) (rows : List Row) (ks y z : List Nat) : Prop := Over n rows ks y z ∧ ∀ z', Over n rows ks y z' → ∀ j, at0 z j ≤ at0 z' j

theorem at0_append {b : Nat} : ∀ {as : List Nat} {j : Nat}, at0 (as ++ [b]) j = if j < as.length then at0 as j else if j = as.length then b else 0
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: as, j + 1 => by
    show at0 (as ++ [b]) j = if j + 1 < as.length + 1 then at0 as j else if j + 1 = as.length + 1 then b else 0
    rw [at0_append]
    by_cases h1 : j < as.length
    · rw [ite_eq_left h1, ite_eq_left (Nat.succ_lt_succ h1)]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (Nat.lt_of_succ_lt_succ h)]
      by_cases h2 : j = as.length
      · rw [ite_eq_left h2, ite_eq_left (congrArg Nat.succ h2)]
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 (Nat.succ.inj h)]

theorem at0_without {i : Nat} {z : List Nat} : ∀ {j : Nat}, at0 (without i z) j = if j < i then at0 z j else at0 z (j + 1) := by
  induction z generalizing i with
  | nil => intro j; cases i <;> cases j <;> exact (ite_self _).symm
  | cons x z ih =>
    intro j
    cases i with
    | zero => rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
    | succ i =>
      cases j with
      | zero => rw [ite_eq_left (Nat.succ_pos _)]; rfl
      | succ j =>
        show at0 (without i z) j = _
        rw [ih]
        by_cases h : j < i
        · rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]; rfl
        · rw [ite_eq_right h, ite_eq_right fun h' => h (Nat.lt_of_succ_lt_succ h')]; rfl

theorem without_le {i : Nat} {z z' : List Nat} (h : ∀ j, at0 z j ≤ at0 z' j) (j : Nat) : at0 (without i z) j ≤ at0 (without i z') j := by
  rw [at0_without, at0_without]
  split
  · exact h j
  · exact h (j + 1)

theorem forget_le : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {z z' : List Nat}, (∀ j, at0 z j ≤ at0 z' j) → ∀ j, at0 (c.forget z) j ≤ at0 (c.forget z') j
  | _, _, _, _, .done, _, _, h => h
  | _, _, _, _, .take _ _ _ _ rest, _, _, h => forget_le rest (without_le h)

theorem hiddenOf_le : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {z z' : List Nat}, (∀ j, at0 z j ≤ at0 z' j) → ∀ j, at0 (hiddenOf c z) j ≤ at0 (hiddenOf c z') j
  | _, _, _, _, .done, _, _, _, _ => Nat.le_refl _
  | _, _, _, _, .take i _ _ _ rest, z, z', h, j => by
    show at0 (hiddenOf rest _ ++ [_]) j ≤ at0 (hiddenOf rest _ ++ [_]) j
    rw [at0_append, at0_append, hiddenOf_length rest (without i z) (without i z')]
    split
    · exact hiddenOf_le rest (without_le h) j
    · split
      · exact h i
      · exact Nat.le_refl _

theorem hidden_le (o : Outcome n rows) {z z' : List Nat} (h : ∀ j, at0 z j ≤ at0 z' j) (j : Nat) : at0 (hidden o z) j ≤ at0 (hidden o z') j := by
  obtain ⟨c, e, taken, todo⟩ := o
  cases e with
  | complete | wide | absent => exact hiddenOf_le c h j
  | residual x i l ok why =>
    cases j with
    | zero => exact forget_le c h i
    | succ j => exact hiddenOf_le c h j

theorem hidden_length (o : Outcome n rows) (z z' : List Nat) : (hidden o z).length = (hidden o z').length := by
  obtain ⟨c, e, taken, todo⟩ := o
  cases e with
  | complete | wide | absent => exact hiddenOf_length c z z'
  | residual x i l ok why => exact congrArg Nat.succ (hiddenOf_length c z z')

/-- **If one solution is least at each place, it is the one that is given back**, by every outcome. -/
theorem lift_least (o : Outcome n rows) {y z : List Nat} (h : LeastOver n rows o.kept y z) : o.lift y = z := by
  obtain ⟨hy, hh⟩ := (holds_iff o).mpr ⟨z, h.1⟩
  have hl := lift_over o hy hh
  refine same_of_hidden o hl.1 h.1.1 (hl.2.2.trans h.1.2.2.symm) ((lift_first o h.1).antisymm (hidden_length o _ _) ?_)
  exact hidden_le o (h.2 _ hl)

/-- So two outcomes that keep the same unknowns give the same solution back there, and **every** reader may go from one to the other. -/
theorem least_same {o o' : Outcome n rows} (hk : o.kept = o'.kept) {y z : List Nat} (h : LeastOver n rows o.kept y z) : o.lift y = o'.lift y :=
  (lift_least o h).trans (lift_least o' (hk ▸ h)).symm

/-! ## The original term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValueAnswer (reachOk_sound)

/-- **What the client reads is a run of the term**, in step M29's grammar, where the first unknown is the result: the first number of the solution is a value. -/
theorem use_derives {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (hf : FirstResult ρ e = true) {P : List Nat → β}
    {o : Outcome (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)} {y : List Nat} {b : β} (h : use P o y = some b) :
    ∃ z, P z = b ∧ at_ o.kept z = y ∧ ∀ v : Val a, v.num? = some (at0 z 0) → Derives ρ e v :=
  let ⟨z, ⟨h1, h2, h3⟩, hb⟩ := use_some h
  ⟨z, hb, h3, fun _ hm => (reachOk_sound (reachOk_of_first hf hm h1 (rowsOf_holds.mp h2) rfl)).derives⟩

end Cleap.Bridge.M71Client
