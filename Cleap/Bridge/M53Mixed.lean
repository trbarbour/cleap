import Cleap.Bridge.M35Chain
import Cleap.Bridge.M44Scale

/-!
# Cleap.Bridge.M53Mixed: several hidden unknowns with any coefficients, for as long as rows suffice (step M53, an experiment)

doc/TASK-LEAN-AFTER-654.md M53; doc/reports/REPORT-M53.md. Step M44 takes one hidden unknown out, whatever its coefficients are. What is left can have a
condition on remainders, and then the next unknown can't go that way. Here the step is repeated in a given order **while only rows are left**. No rule and
no table reads this module.

* `rowsOnly`: the needs of the others as rows, if all of them are rows. This is the only reason to go on.
* `Chain n rows m out`: the links from the rows of `n` unknowns to those of `m`. The numbers are in the type, so a link with a wrong place can't be written.
* `End`: why it ends there. **At a condition on remainders the end keeps that condition**, with the unknown taken out as well.
* `Outcome`: chain and end. `outcome_iff`: **whatever the end is, what is left holds at `y` exactly when `y` is the visible part of a solution.**
  `lift_solution`: the hidden numbers are put back through all links.
* `run`: the driver, for original places in the order in which they go. `run_iff`, `run_perm`: orders that took out the same unknowns leave the same relation.
* `run_extends`: where step M35 comes to the end, this does too, with the same rows.
* `derives_iff_visible`: the values of a term, where its result is the first unknown.
-/

namespace Cleap.Bridge.M53Mixed

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split_iff project_iff Stop
open Cleap.Bridge.M35Chain (leaves without_map without_insertAt at0_map without_idxOf erase_all_perm erase_cons_if)
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale

/-! ## When rows suffice -/

/-- **The needs as rows**, unless there is a condition on remainders among them. -/
def rowsOnly : List Need → Option (List Row)
  | [] => some []
  | .row r :: qs => (rowsOnly qs).map (r :: ·)
  | .parity _ _ :: _ => none

theorem rowsOnly_some : ∀ {qs : List Need} {rs : List Row}, rowsOnly qs = some rs → qs = rs.map .row
  | [], _, h => by cases h; rfl
  | .row r :: qs, rs, h => by
    unfold rowsOnly at h
    cases hq : rowsOnly qs with
    | none => rw [hq] at h; cases h
    | some ss => rw [hq] at h; cases h; exact congrArg (Need.row r :: ·) (rowsOnly_some hq)
  | .parity _ _ :: _, _, h => by cases h

theorem rowsOnly_map : ∀ rs : List Row, rowsOnly (rs.map .row) = some rs
  | [] => rfl
  | r :: rs => by show (rowsOnly (rs.map .row)).map (r :: ·) = _; rw [rowsOnly_map rs]; rfl

/-- **It refuses exactly where there is a condition on remainders.** -/
theorem rowsOnly_none : ∀ {qs : List Need}, rowsOnly qs = none ↔ ∃ l u, Need.parity l u ∈ qs
  | [] => ⟨nofun, fun ⟨_, _, h⟩ => nomatch h⟩
  | .parity l u :: _ => ⟨fun _ => ⟨l, u, .head _⟩, fun _ => rfl⟩
  | .row r :: qs => by
    have ih := rowsOnly_none (qs := qs)
    constructor
    · intro h
      unfold rowsOnly at h
      cases hq : rowsOnly qs with
      | some _ => rw [hq] at h; cases h
      | none => obtain ⟨l, u, hm⟩ := ih.mp hq; exact ⟨l, u, .tail _ hm⟩
    · rintro ⟨l, u, hm⟩
      cases hm with
      | tail _ hm => unfold rowsOnly; rw [ih.mpr ⟨l, u, hm⟩]; rfl

/-- **The rows say what the needs say.** -/
theorem rowsOnly_iff {d : Nat} {qs : List Need} {rs : List Row} (h : rowsOnly qs = some rs) (y : List Nat) : AllHold d qs y ↔ Holds rs y := by
  rw [rowsOnly_some h]
  exact ⟨fun hq r hr => hq _ (List.mem_map.mpr ⟨r, hr, rfl⟩), fun hr q hq => by obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hq; exact hr r hm⟩

/-! ## Chains -/

/-- **Eliminations one after another**, from the rows of `n` unknowns to those of `m`. `i` is a place among the unknowns that are there at that moment. -/
inductive Chain : (n : Nat) → List Row → (m : Nat) → List Row → Type where
  | done {n : Nat} {rows : List Row} : Chain n rows n rows
  | take {n m : Nat} {rows next out : List Row} (i : Nat) (l : Left) (ok : takeOutAny (n + 1) i rows = .ok l) (suffice : rowsOnly l.needs = some next)
      (rest : Chain n next m out) : Chain (n + 1) rows m out

variable {α β : Type} {n m : Nat} {rows out : List Row}

/-- The list without the places of the chain. -/
def Chain.forget : {n m : Nat} → {rows out : List Row} → Chain n rows m out → List α → List α
  | _, _, _, _, .done, xs => xs
  | _, _, _, _, .take i _ _ _ rest, xs => rest.forget (without i xs)

/-- **The hidden numbers put back**, the last one taken out first. Each is the least for those that are there already (`takeOutAny_witness`). -/
def Chain.lift : {n m : Nat} → {rows out : List Row} → Chain n rows m out → List Nat → List Nat
  | _, _, _, _, .done, y => y
  | _, _, _, _, .take i l _ _ rest, y => let z := rest.lift y; insertAt i (l.witness z) z

/-- The magnitudes to which the columns were scaled. -/
def Chain.magnitudes : {n m : Nat} → {rows out : List Row} → Chain n rows m out → List Nat
  | _, _, _, _, .done => []
  | _, _, _, _, .take _ l _ _ rest => l.magnitude :: rest.magnitudes

/-- The numbers of rows after each link. -/
def Chain.counts : {n m : Nat} → {rows out : List Row} → Chain n rows m out → List Nat
  | _, _, _, _, .done => []
  | _, _, _, _, .take (next := next) _ _ _ _ rest => next.length :: rest.counts

/-- A link's place is one of the unknowns, by the reply of step M44. -/
theorem place_lt {i : Nat} {l : Left} (h : takeOutAny n i rows = .ok l) : i < n := (takeOutAny_ok h).2.1

theorem Chain.forget_map (f : α → β) : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) (xs : List α), c.forget (xs.map f) = (c.forget xs).map f
  | _, _, _, _, .done, _ => rfl
  | _, _, _, _, .take i _ _ _ rest, xs => by
    show rest.forget (without i (xs.map f)) = _
    rw [without_map, rest.forget_map f]; rfl

theorem Chain.forget_length : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {xs : List α}, xs.length = n → (c.forget xs).length = m
  | _, _, _, _, .done, _, h => h
  | _, _, _, _, .take i _ ok _ rest, xs, h => rest.forget_length (by
      have := length_without (y := xs) (h ▸ place_lt ok); omega)

theorem Chain.lift_length : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {y : List Nat}, y.length = m → (c.lift y).length = n
  | _, _, _, _, .done, _, h => h
  | _, _, _, _, .take i l ok _ rest, y, h => by
    have hi := place_lt ok
    have := rest.lift_length h
    show (insertAt i (l.witness (rest.lift y)) (rest.lift y)).length = _
    rw [length_insertAt (by omega), this]

/-- Putting the hidden numbers back doesn't touch the visible ones. -/
theorem Chain.forget_lift : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {y : List Nat}, y.length = m → c.forget (c.lift y) = y
  | _, _, _, _, .done, _, _ => rfl
  | _, _, _, _, .take i l ok _ rest, y, h => by
    have hi := place_lt ok
    show rest.forget (without i (insertAt i (l.witness (rest.lift y)) (rest.lift y))) = y
    rw [without_insertAt (by rw [rest.lift_length h]; omega)]
    exact rest.forget_lift h

/-- **From the end to the start.** -/
theorem Chain.lift_holds : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {y : List Nat}, Holds out y → Holds rows (c.lift y)
  | _, _, _, _, .done, _, h => h
  | _, _, _, _, .take _ _ ok hs rest, _, h => (takeOutAny_witness ok ((rowsOnly_iff hs _).mpr (rest.lift_holds h))).1

/-- **From the start to the end.** -/
theorem Chain.forget_holds : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {z : List Nat}, z.length = n → Holds rows z → Holds out (c.forget z)
  | _, _, _, _, .done, _, _, h => h
  | _, _, _, _, .take i _ ok hs rest, z, hl, h => by
    have hi : i < z.length := hl ▸ place_lt ok
    refine rest.forget_holds (by have := length_without hi; omega) ((rowsOnly_iff hs _).mp ((takeOutAny_iff ok _).mpr ⟨at0 z i, ?_⟩))
    rw [insertAt_without hi]; exact h

/-! ## The end of a chain -/

/-- **Why a chain ends**, for the rows of `m` unknowns to which it leads. `at_` is the original place of the unknown whose turn it was. **None of these says
that the rows have no solution.** -/
inductive End (m : Nat) (rows : List Row) : Type where
  /-- All unknowns of the order are out. -/
  | complete
  /-- **The unknown at `i` is out as well, but not all that is left are rows.** So the next one can't go this way. -/
  | residual (at_ i : Nat) (l : Left) (ok : takeOutAny m i rows = .ok l) (why : rowsOnly l.needs = none)
  /-- What is left without it would be more than the limit. It is still there. -/
  | wide (at_ needed : Nat)
  /-- It isn't one of the unknowns, or it is out already. -/
  | absent (at_ : Nat)

namespace End

/-- The number of unknowns that are left. -/
def size : End m rows → Nat
  | .residual .. => m - 1
  | _ => m

/-- What is left for them. -/
def Holds : End m rows → List Nat → Prop
  | .residual _ _ l _ _, y => l.Holds y
  | _, y => M25Box.Holds rows y

instance : (e : End m rows) → (y : List Nat) → Decidable (e.Holds y)
  | .residual _ _ l _ _, y => inferInstanceAs (Decidable (l.Holds y))
  | .complete, y | .wide .., y | .absent _, y => inferInstanceAs (Decidable (∀ r ∈ rows, value r y ≤ 0))

def forget : End m rows → List α → List α
  | .residual _ i _ _ _, xs => without i xs
  | _, xs => xs

def lift : End m rows → List Nat → List Nat
  | .residual _ i l _ _, y => insertAt i (l.witness y) y
  | _, y => y

def isComplete : End m rows → Bool
  | .complete => true
  | _ => false

theorem forget_map (f : α → β) (e : End m rows) (xs : List α) : e.forget (xs.map f) = (e.forget xs).map f := by
  cases e with
  | residual _ i => exact without_map f i xs
  | _ => rfl

theorem forget_length (e : End m rows) {xs : List α} (h : xs.length = m) : (e.forget xs).length = e.size := by
  cases e with
  | residual _ i l ok => have := length_without (y := xs) (h ▸ place_lt ok); show (without i xs).length = m - 1; omega
  | _ => exact h

theorem lift_length (e : End m rows) {y : List Nat} (h : y.length = e.size) : (e.lift y).length = m := by
  cases e with
  | residual _ i l ok =>
    have hi := place_lt ok
    have h : y.length = m - 1 := h
    show (insertAt i _ y).length = m
    rw [length_insertAt (by omega)]; omega
  | _ => exact h

theorem forget_lift (e : End m rows) {y : List Nat} (h : y.length = e.size) : e.forget (e.lift y) = y := by
  cases e with
  | residual _ i l ok =>
    have hi := place_lt ok
    have h : y.length = m - 1 := h
    exact without_insertAt (by omega)
  | _ => rfl

theorem lift_holds (e : End m rows) {y : List Nat} (h : e.Holds y) : M25Box.Holds rows (e.lift y) := by
  cases e with
  | residual _ i l ok => exact (takeOutAny_witness ok h).1
  | _ => exact h

theorem forget_holds (e : End m rows) {z : List Nat} (hl : z.length = m) (h : M25Box.Holds rows z) : e.Holds (e.forget z) := by
  cases e with
  | residual _ i l ok => exact (takeOutAny_iff ok (without i z)).mpr ⟨at0 z i, by rw [insertAt_without (hl ▸ place_lt ok)]; exact h⟩
  | _ => exact h

end End

/-! ## A chain with its end -/

/-- **What the driver gives in every case.** `taken` has the original places of the unknowns that are out, and `todo` the rest of the order. -/
structure Outcome (n : Nat) (rows : List Row) where
  {m : Nat}
  {out : List Row}
  chain : Chain n rows m out
  fin : End m out
  taken : List Nat
  todo : List Nat

namespace Outcome

/-- The number of unknowns that are left. -/
def size (o : Outcome n rows) : Nat := o.fin.size

/-- What is left for them: rows, or at a `residual` end rows and conditions on remainders. -/
def Holds (o : Outcome n rows) (y : List Nat) : Prop := o.fin.Holds y

instance (o : Outcome n rows) (y : List Nat) : Decidable (o.Holds y) := inferInstanceAs (Decidable (o.fin.Holds y))

/-- The visible part of a list. -/
def forget (o : Outcome n rows) (xs : List α) : List α := o.fin.forget (o.chain.forget xs)

/-- The hidden numbers put back. -/
def lift (o : Outcome n rows) (y : List Nat) : List Nat := o.chain.lift (o.fin.lift y)

/-- **The original places of the unknowns that are left**, in the original order. -/
def kept (o : Outcome n rows) : List Nat := o.forget (List.range n)

end Outcome

theorem forget_length (o : Outcome n rows) {xs : List α} (h : xs.length = n) : (o.forget xs).length = o.size := o.fin.forget_length (o.chain.forget_length h)

/-- **What is left of a point is its numbers at the kept places.** -/
theorem forget_eq_kept (o : Outcome n rows) {z : List Nat} (h : z.length = n) : o.forget z = o.kept.map (at0 z) := by
  subst h
  unfold Outcome.kept Outcome.forget
  rw [← End.forget_map, ← Chain.forget_map, at0_map]

/-- **The way back through all links**: the hidden numbers make a solution of the original rows, and the visible ones stay as they are. -/
theorem lift_solution (o : Outcome n rows) {y : List Nat} (hy : y.length = o.size) (h : o.Holds y) :
    (o.lift y).length = n ∧ Holds rows (o.lift y) ∧ o.forget (o.lift y) = y := by
  have hl := o.fin.lift_length hy
  refine ⟨o.chain.lift_length hl, o.chain.lift_holds (o.fin.lift_holds h), ?_⟩
  unfold Outcome.forget Outcome.lift
  rw [o.chain.forget_lift hl, o.fin.forget_lift hy]

/-- **An outcome is exact, whatever its end**: what is left holds at `y` exactly when `y` is the visible part of a solution of the original rows. -/
theorem outcome_iff (o : Outcome n rows) {y : List Nat} (hy : y.length = o.size) : o.Holds y ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ o.forget z = y :=
  ⟨fun h => ⟨_, lift_solution o hy h⟩, fun ⟨_, hl, h, e⟩ => e ▸ o.fin.forget_holds (o.chain.forget_length hl) (o.chain.forget_holds hl h)⟩

/-- **Outcomes that keep the same unknowns have the same visible relation**, whatever their orders and ends. -/
theorem same_visible (o o' : Outcome n rows) (hk : o.kept = o'.kept) {y : List Nat} (hy : y.length = o.size) : o.Holds y ↔ o'.Holds y := by
  have hs : o.size = o'.size := by
    rw [← forget_length o (List.length_range (n := n)), ← forget_length o' (List.length_range (n := n))]
    exact congrArg List.length hk
  rw [outcome_iff o hy, outcome_iff o' (hs ▸ hy)]
  have e : ∀ z : List Nat, z.length = n → o.forget z = o'.forget z := fun z hz => by rw [forget_eq_kept o hz, forget_eq_kept o' hz, hk]
  exact ⟨fun ⟨z, hl, h, he⟩ => ⟨z, hl, h, (e z hl).symm.trans he⟩, fun ⟨z, hl, h, he⟩ => ⟨z, hl, h, (e z hl).trans he⟩⟩

/-- **What is left has a solution exactly when the original rows have one.** -/
theorem empty_iff (o : Outcome n rows) : (∃ y : List Nat, y.length = o.size ∧ o.Holds y) ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z :=
  ⟨fun ⟨_, hy, h⟩ => ⟨_, (lift_solution o hy h).1, (lift_solution o hy h).2.1⟩,
    fun ⟨z, hl, h⟩ => ⟨o.forget z, forget_length o hl, (outcome_iff o (forget_length o hl)).mpr ⟨z, hl, h, rfl⟩⟩⟩

/-! ## The driver -/

/-- The result of a reply that isn't an error. -/
def resultOf {ε : Type} : (r : Except ε α) → (∃ a, r = .ok a) → { a : α // r = .ok a }
  | .ok a, _ => ⟨a, rfl⟩
  | .error _, h => absurd h nofun

/-- One more link in front. -/
def Outcome.cons {next : List Row} (x i : Nat) (l : Left) (ok : takeOutAny (n + 1) i rows = .ok l) (suffice : rowsOnly l.needs = some next)
    (o : Outcome n next) : Outcome (n + 1) rows := ⟨.take i l ok suffice o.chain, o.fin, x :: o.taken, o.todo⟩

/-- One step: the unknown `x`, at the place `i` of those that are there, with step M44's reply for it. `rest` goes on with the rows, if only rows are left.
The number of needs is computed before they are made. -/
def step (limit x i : Nat) (order : List Nat) (l : { l // takeOutAny (n + 1) i rows = .ok l }) (rest : (next : List Row) → Outcome n next) :
    Outcome (n + 1) rows :=
  if leaves l.1.parts ≤ limit then
    match hs : rowsOnly l.1.needs with
    | some next => (rest next).cons x i l.1 l.2 hs
    | none => ⟨.done, .residual x i l.1 l.2 hs, [x], order⟩
  else ⟨.done, .wide x (leaves l.1.parts), [], x :: order⟩

/-- **The driver.** `names` has the original places of the unknowns that are still there, and `order` those that go, one after another. -/
def go (limit : Nat) : (n : Nat) → (names : List Nat) → names.length = n → (order : List Nat) → (rows : List Row) → Outcome n rows
  | _, _, _, [], _ => ⟨.done, .complete, [], []⟩
  | 0, _, _, x :: order, _ => ⟨.done, .absent x, [], x :: order⟩
  | n + 1, names, hn, x :: order, rows =>
    if hx : x ∈ names then
      have hw := without_idxOf x names hx
      step limit x (names.idxOf x) order (resultOf (takeOutAny (n + 1) (names.idxOf x) rows) (takeOutAny_total (hn ▸ hw.2.2) rows))
        (go limit n (names.erase x) (by omega) order)
    else ⟨.done, .absent x, [], x :: order⟩

/-- For the rows of `n` unknowns. -/
def run (limit n : Nat) (order : List Nat) (rows : List Row) : Outcome n rows := go limit n (List.range n) List.length_range order rows

/-- **Every way through one step of the driver.** What is shown for the five ends of a step holds of every run. -/
theorem go_induct {limit : Nat} {P : (n : Nat) → List Nat → List Nat → (rows : List Row) → Outcome n rows → Prop}
    (complete : ∀ {n names rows}, names.length = n → P n names [] rows ⟨.done, .complete, [], []⟩)
    (absent : ∀ {n names x order rows}, names.length = n → x ∉ names → P n names (x :: order) rows ⟨.done, .absent x, [], x :: order⟩)
    (wide : ∀ {n names x order rows l}, names.length = n + 1 → x ∈ names → takeOutAny (n + 1) (names.idxOf x) rows = .ok l → limit < leaves l.parts →
      P (n + 1) names (x :: order) rows ⟨.done, .wide x (leaves l.parts), [], x :: order⟩)
    (residual : ∀ {n names x order rows l} (_ : names.length = n + 1) (_ : x ∈ names) (ok : takeOutAny (n + 1) (names.idxOf x) rows = .ok l)
      (_ : leaves l.parts ≤ limit) (hs : rowsOnly l.needs = none), P (n + 1) names (x :: order) rows ⟨.done, .residual x _ l ok hs, [x], order⟩)
    (link : ∀ {n names x order rows l next o} (_ : names.length = n + 1) (_ : x ∈ names) (ok : takeOutAny (n + 1) (names.idxOf x) rows = .ok l)
      (_ : leaves l.parts ≤ limit) (hs : rowsOnly l.needs = some next), P n (names.erase x) order next o → P (n + 1) names (x :: order) rows (o.cons x _ l ok hs)) :
    ∀ (n : Nat) (names : List Nat) (hn : names.length = n) (order : List Nat) (rows : List Row), P n names order rows (go limit n names hn order rows)
  | _, _, hn, [], _ => by unfold go; exact complete hn
  | 0, names, hn, x :: order, _ => by
    unfold go; exact absent hn (by rw [List.eq_nil_of_length_eq_zero hn]; nofun)
  | n + 1, names, hn, x :: order, rows => by
    unfold go
    by_cases hx : x ∈ names
    · rw [dite_eq_left hx]
      have key : ∀ l, P (n + 1) names (x :: order) rows (step limit x (names.idxOf x) order l
          (go limit n (names.erase x) (by have := without_idxOf x names hx; omega) order)) := fun l => by
        unfold step
        by_cases hl : leaves l.1.parts ≤ limit
        · rw [ite_eq_left hl]
          split
          · rename_i hs; exact link hn hx l.2 hl hs (go_induct complete absent wide residual link ..)
          · rename_i hs; exact residual hn hx l.2 hl hs
        · rw [ite_eq_right hl]; exact wide hn hx l.2 (Nat.lt_of_not_le hl)
      exact key _
    · rw [dite_eq_right hx]; exact absent hn hx

variable {limit : Nat} {order order' : List Nat}

/-- **The order is split into what is out and what isn't**, and all of it is out where the end is complete. -/
theorem run_order : (run limit n order rows).taken ++ (run limit n order rows).todo = order ∧
    ((run limit n order rows).fin.isComplete = true → (run limit n order rows).taken = order) :=
  go_induct (P := fun _ _ order _ o => o.taken ++ o.todo = order ∧ (o.fin.isComplete = true → o.taken = order))
    (fun _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ => ⟨rfl, nofun⟩) (fun _ _ _ _ => ⟨rfl, nofun⟩) (fun _ _ _ _ _ => ⟨rfl, nofun⟩)
    (fun _ _ _ _ _ ih => ⟨congrArg _ ih.1, fun h => congrArg _ (ih.2 h)⟩) ..

theorem go_kept (hn : (List.range n).length = n) : (go limit n (List.range n) hn order rows).forget (List.range n) =
      (go limit n (List.range n) hn order rows).taken.foldl List.erase (List.range n) ∧
    (go limit n (List.range n) hn order rows).size + (go limit n (List.range n) hn order rows).taken.length = n :=
  go_induct (P := fun n names _ _ o => o.forget names = o.taken.foldl List.erase names ∧ o.size + o.taken.length = n)
    (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ hx _ _ _ => ⟨(without_idxOf _ _ hx).1, rfl⟩)
    (fun {n names x _ _ _ _ o} _ hx _ _ _ ih => ⟨by
      show o.forget (without (names.idxOf x) names) = _
      rw [(without_idxOf x names hx).1]; exact ih.1, by
      show o.size + (o.taken.length + 1) = n + 1
      rw [← Nat.add_assoc, ih.2]⟩) ..

/-- **What is kept**: the original places without those that are out. -/
theorem run_kept : (run limit n order rows).kept = (run limit n order rows).taken.foldl List.erase (List.range n) := (go_kept _).1

theorem run_size : (run limit n order rows).size + (run limit n order rows).taken.length = n := (go_kept _).2

/-- **The driver is exact in every case**, in terms of the original places. -/
theorem run_iff {y : List Nat} (hy : y.length = (run limit n order rows).size) :
    (run limit n order rows).Holds y ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ (run limit n order rows).kept.map (at0 z) = y := by
  rw [outcome_iff _ hy]
  exact ⟨fun ⟨z, hl, h, e⟩ => ⟨z, hl, h, (forget_eq_kept _ hl).symm.trans e⟩, fun ⟨z, hl, h, e⟩ => ⟨z, hl, h, (forget_eq_kept _ hl).trans e⟩⟩

/-- **Two orders that took out the same unknowns leave the same relation**, with any limits, and with a condition on remainders at the end or without. The
hidden numbers that are put back can differ. -/
theorem run_perm {limit' : Nat} (hp : (run limit n order rows).taken.Perm (run limit' n order' rows).taken) {y : List Nat}
    (hy : y.length = (run limit n order rows).size) : (run limit n order rows).Holds y ↔ (run limit' n order' rows).Holds y :=
  same_visible _ _ (by rw [run_kept, run_kept, erase_all_perm hp]) hy

theorem mem_erase_ne {x y : Nat} (hn : y ≠ x) : ∀ {xs : List Nat}, y ∈ xs → y ∈ xs.erase x
  | a :: xs, h => by
    rw [erase_cons_if]
    cases h with
    | head => rw [ite_eq_right hn]; exact .head _
    | tail _ h =>
      by_cases e : a = x
      · rw [ite_eq_left e]; exact h
      · rw [ite_eq_right e]; exact .tail _ (mem_erase_ne hn h)

/-- **A place is refused only where it isn't an unknown, or is out already.** -/
theorem run_absent {x : Nat} (h : (run limit n order rows).fin = .absent x) : ¬ x < n ∨ x ∈ (run limit n order rows).taken := by
  have key := go_induct (limit := limit) (P := fun _ names _ _ o => ∀ x, o.fin = .absent x → x ∉ names ∨ x ∈ o.taken)
    (fun _ _ h => nomatch h) (fun _ hx _ h => by cases h; exact .inl hx) (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h)
    (fun {_ names x _ _ _ _ _} _ _ _ _ _ ih y h => by
      by_cases e : y = x
      · exact .inr (e ▸ .head _)
      · refine (ih y h).imp (fun hn hm => hn ?_) (.tail _)
        exact mem_erase_ne e hm) n (List.range n) List.length_range order rows x h
  exact key.imp (fun h hx => h (List.mem_range.mpr hx)) id

/-! ## The number of rows -/

theorem needs_length (d : Nat) (p : Parts) : (M36Even.needs d p).length = leaves p := by
  unfold M36Even.needs leaves
  rw [List.length_append, List.length_map, List.length_append]
  refine congrArg (p.free.length + p.uppers.length + ·) ?_
  induction p.lowers with
  | nil => exact (Nat.zero_mul _).symm
  | cons l ls ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- **No list of rows was longer than the limit.** -/
theorem run_counts : ∀ k ∈ (run limit n order rows).chain.counts, k ≤ limit := by
  refine go_induct (P := fun _ _ _ _ o => ∀ k ∈ o.chain.counts, k ≤ limit) (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    (fun _ _ _ _ _ _ h => nomatch h) (fun {_ _ _ _ _ l next _} _ _ _ hl hs ih k hk => ?_) n (List.range n) List.length_range order rows
  · cases hk with
      | head =>
        have h1 : l.needs.length = next.length := by rw [rowsOnly_some hs, List.length_map]
        have h2 : l.needs.length = leaves l.parts := needs_length ..
        rw [← h1, h2]; exact hl
      | tail _ hk => exact ih k hk

/-! ## Step M35 is the case of the coefficients 0, 1 and -1 -/

theorem split_units {i : Nat} : ∀ {rows : List Row} {j : Nat} {p : Parts}, split i j rows = .ok p → ∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs = 1
  | [], _, _, _ => nofun
  | r :: rows, j, p, h => by
    unfold split at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨q, hq, -⟩ := map_ok h
      exact List.forall_mem_cons.mpr ⟨fun h0 => absurd hc h0, split_units hq⟩
    · split at h
      · rename_i hc
        obtain ⟨q, hq, -⟩ := map_ok h
        exact List.forall_mem_cons.mpr ⟨fun _ => by rw [hc]; rfl, split_units hq⟩
      · split at h
        · rename_i hc
          obtain ⟨q, hq, -⟩ := map_ok h
          exact List.forall_mem_cons.mpr ⟨fun _ => by rw [hc]; rfl, split_units hq⟩
        · cases h

theorem splitBy_one (i : Nat) : ∀ (rows : List Row) (j : Nat), splitBy 1 i j rows = split i j rows
  | [], _ => rfl
  | r :: rows, j => by unfold splitBy split; rw [splitBy_one i rows]; rfl

theorem join_one (l u : Row) : join 1 l u = .row (meet l u) := by
  have he : even 1 l = true := List.all_eq_true.mpr fun c _ => beq_iff_eq.mpr (Int.emod_one c)
  unfold join
  rw [ite_eq_left he]
  have : (1 : Nat) * ceil (1 : Nat) l.2 = l.2 := by
    unfold ceil
    show (1 : Int) * -(-l.2 / 1) = l.2
    rw [Int.ediv_one, Int.one_mul, Int.neg_neg]
  rw [this]; rfl

/-- **Where step M29 takes the unknown out, step M44 leaves the same rows**, and no condition on remainders. -/
theorem takeOutAny_units {i : Nat} (hi : i < n) {p : Parts} (h : split i 0 rows = .ok p) :
    takeOutAny n i rows = .ok ⟨1, p⟩ ∧ rowsOnly (Left.needs ⟨1, p⟩) = some p.project := by
  have hu := split_units h
  have hc : common i rows = 1 := Nat.dvd_one.mp (common_least fun r hr h0 => by rw [hu r hr h0]; exact Nat.dvd_refl 1)
  have hs : scaled 1 i rows = rows := by
    unfold scaled
    refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
    unfold scaleRow factor
    by_cases h0 : cAt r.1 i = 0
    · rw [ite_eq_left h0]; exact scale_one r
    · rw [ite_eq_right h0, hu r hr h0]; exact scale_one r
  constructor
  · unfold takeOutAny takeOut
    dsimp only
    rw [hc, hs, ite_eq_right Nat.one_ne_zero, ite_eq_right (Nat.not_le.mpr hi), splitBy_one, h]; rfl
  · have : Left.needs ⟨1, p⟩ = p.project.map .row := by
      show (p.free ++ p.uppers).map Need.row ++ p.lowers.flatMap (fun l => p.uppers.map (join 1 l)) = _
      unfold Parts.project
      rw [List.map_append (f := Need.row) (l₁ := p.free ++ p.uppers)]
      refine congrArg _ ?_
      induction p.lowers with
      | nil => rfl
      | cons l ls ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, List.map_map]
        exact congrArg (· ++ _) (List.map_congr_left fun u _ => join_one l u)
    rw [this]; exact rowsOnly_map _

/-- One link of step M35's driver, and the rest. -/
theorem units_step {names : List Nat} {x after : Nat} {r : M35Chain.Result rows} (h : M35Chain.go limit names (x :: order) after rows = .ok r) :
    x ∈ names ∧ ∃ p, split (names.idxOf x) 0 rows = .ok p ∧ leaves p ≤ limit ∧
      ∃ r', M35Chain.go limit (names.erase x) order (after + 1) p.project = .ok r' ∧ r'.out = r.out := by
  unfold M35Chain.go at h
  split at h
  · rename_i hx
    split at h
    · cases h
    · rename_i p hp
      split at h
      · rename_i hl
        split at h
        · cases h
        · rename_i r' hr; cases h; exact ⟨hx, p, hp, hl, r', hr, rfl⟩
      · cases h
  · cases h

/-- **Where step M35 comes to the end, this driver does too, with the same rows.** So nothing is lost against it. -/
theorem run_extends {r : M35Chain.Result rows} (h : M35Chain.run limit n order rows = .ok r) :
    (run limit n order rows).fin.isComplete = true ∧ (run limit n order rows).out = r.out := by
  -- step M44's reply for the first unknown is step M35's
  have same : ∀ {n names x order after} {rows : List Row} {l : Left} {r : M35Chain.Result rows}, names.length = n + 1 →
      takeOutAny (n + 1) (names.idxOf x) rows = .ok l → M35Chain.go limit names (x :: order) after rows = .ok r →
      leaves l.parts ≤ limit ∧ ∃ next, rowsOnly l.needs = some next ∧ ∃ r', M35Chain.go limit (names.erase x) order (after + 1) next = .ok r' ∧ r'.out = r.out :=
    fun hn ok h => by
      obtain ⟨hx, p, hp, hl, h⟩ := units_step h
      obtain ⟨h1, h2⟩ := takeOutAny_units (hn ▸ (without_idxOf _ _ hx).2.2) hp
      rw [h1] at ok; cases ok
      exact ⟨hl, _, h2, h⟩
  refine go_induct (limit := limit) (P := fun _ names order rows o => ∀ (after : Nat) (r : M35Chain.Result rows),
    M35Chain.go limit names order after rows = .ok r → o.fin.isComplete = true ∧ o.out = r.out)
    (fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) (fun _ hx _ _ h => absurd (units_step h).1 hx)
    (fun hn _ ok hl _ _ h => absurd (same hn ok h).1 (Nat.not_le.mpr hl))
    (fun hn _ ok _ hs _ _ h => by obtain ⟨-, _, h, -⟩ := same hn ok h; rw [hs] at h; cases h)
    (fun hn _ ok _ hs ih _ _ h => by
      obtain ⟨-, _, h, r', h1, h2⟩ := same hn ok h
      rw [hs] at h; cases h
      obtain ⟨h3, h4⟩ := ih _ r' h1
      exact ⟨h3, h4.trans h2⟩) n (List.range n) List.length_range order rows 0 r h

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValueAnswer (reachOk_sound)

/-- **The values of the term, from what is left**, in step M29's grammar, where the first unknown is the result and stays. **The end can be any**: at a condition
on remainders the condition takes part. -/
theorem derives_iff_visible {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (hf : FirstResult ρ e = true)
    (o : Outcome (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)) (hk : o.kept.head? = some 0) {v : Val a} (hv : Total v) {m : Nat}
    (hm : v.num? = some m) : Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 1 = o.size ∧ o.Holds (m :: ys) := by
  obtain ⟨ks, hks⟩ : ∃ ks, o.kept = 0 :: ks := by
    cases hc : o.kept with
    | nil => rw [hc] at hk; cases hk
    | cons k ks => rw [hc] at hk; cases hk; exact ⟨ks, rfl⟩
  constructor
  · intro hd
    obtain ⟨y, m', h1, h2, -, h3, h4⟩ := equation_sol (Under.zero ρ) hv hd (first_result hf).2
    rw [hm] at h3; cases h3
    rw [dot_first_only] at h4
    have hl : ((0 :: ks).map (at0 y)).length = o.size := by rw [List.length_map, ← hks]; exact forget_length o List.length_range
    refine ⟨ks.map (at0 y), hl, ?_⟩
    have := (outcome_iff o hl).mpr ⟨y, h1, rowsOf_holds.mpr h2, by rw [forget_eq_kept o h1, hks]⟩
    rwa [List.map_cons, show at0 y 0 = m by omega] at this
  · rintro ⟨ys, hl, h1⟩
    obtain ⟨z, hz, hh, he⟩ := (outcome_iff o (y := m :: ys) hl).mp h1
    rw [forget_eq_kept o hz, hks, List.map_cons] at he
    exact (reachOk_sound (reachOk_of_first hf hm hz (rowsOf_holds.mp hh) (List.cons.inj he).1)).derives

end Cleap.Bridge.M53Mixed
