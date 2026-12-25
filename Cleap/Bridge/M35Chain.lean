import Cleap.Bridge.M29Range

/-!
# Cleap.Bridge.M35Chain: several hidden unknowns, taken out one after another (step M35, an experiment)

doc/TASK-LEAN-AFTER-588.md M35; doc/reports/REPORT-M35.md. Step M29 takes one hidden unknown out of the rows, exactly, where its coefficients are 0,
1 and -1. Here this is repeated. **No rule and no table reads this module**, and step M29's elimination is used as it is.

* `Chain rows out`: the eliminations that lead from `rows` to `out`. Each link has the place of the unknown among those that are still there, and
  the proof that step M29 supports it in the rows of that moment. So a chain with an unsupported coefficient can't be written down.
* `Chain.forget`: the visible part of a list, for numbers and for names alike. `Chain.kept`: the original places of the unknowns that are left.
* `Chain.lift`: the hidden numbers put back, the last one taken out first. `visible_iff`: **`out` holds at `y` exactly when `y` is the visible part of
  a solution of `rows`**, for a chain of any length.
* `same_visible`: chains that keep the same unknowns have the same visible relation. The hidden numbers that `lift` finds can differ.
* `run`: the driver, for original places in the order in which they go. `run_perm`: **the order makes no difference to the result, where both orders
  come to an end**. One order can be refused where another isn't, and `Stop` says nothing about the rows.
* `derives_iff_visible`: the values of a term, where its result is the first unknown.
-/

namespace Cleap.Bridge.M35Chain

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range

/-! ## Chains -/

/-- **Eliminations one after another.** `i` is a place among the unknowns that are there at that moment. -/
inductive Chain : List Row → List Row → Type where
  | done {rows : List Row} : Chain rows rows
  | take {rows out : List Row} (i : Nat) (p : Parts) (ok : split i 0 rows = .ok p) (rest : Chain p.project out) : Chain rows out

variable {α β : Type} {rows out out' : List Row}

/-- The list without the places of the chain. -/
def Chain.forget : {rows out : List Row} → Chain rows out → List α → List α
  | _, _, .done, xs => xs
  | _, _, .take i _ _ rest, xs => rest.forget (without i xs)

/-- **The hidden numbers put back**, each as the least that works for those that are there already. The unknown that went last comes back first. -/
def Chain.lift : {rows out : List Row} → Chain rows out → List Nat → List Nat
  | _, _, .done, y => y
  | _, _, .take i p _ rest, y => let z := rest.lift y; insertAt i (p.witness z) z

/-- The places as the links have them, each among the unknowns of its moment. -/
def Chain.places : {rows out : List Row} → Chain rows out → List Nat
  | _, _, .done => []
  | _, _, .take i _ _ rest => i :: rest.places

/-- Each place is one of the unknowns of that moment, for `n` at the start and `m` at the end. -/
def Chain.Fits : {rows out : List Row} → Chain rows out → Nat → Nat → Prop
  | _, _, .done, n, m => n = m
  | _, _, .take i _ _ rest, n, m => i < n ∧ rest.Fits (n - 1) m

/-- **The map to the original order**: the places, among `n`, of the unknowns that are left. -/
def Chain.kept (c : Chain rows out) (n : Nat) : List Nat := c.forget (List.range n)

/-! ## Lists -/

theorem without_map (f : α → β) : ∀ (i : Nat) (xs : List α), without i (xs.map f) = (without i xs).map f
  | 0, [] | _ + 1, [] | 0, _ :: _ => rfl
  | i + 1, x :: xs => congrArg (f x :: ·) (without_map f i xs)

theorem without_insertAt : ∀ {i t : Nat} {y : List Nat}, i ≤ y.length → without i (insertAt i t y) = y
  | 0, _, _, _ => rfl
  | _ + 1, _, [], h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _, x :: _, h => congrArg (x :: ·) (without_insertAt (Nat.le_of_succ_le_succ h))

theorem forget_map (f : α → β) : ∀ {rows out : List Row} (c : Chain rows out) (xs : List α), c.forget (xs.map f) = (c.forget xs).map f
  | _, _, .done, _ => rfl
  | _, _, .take i _ _ rest, xs => by
    show rest.forget (without i (xs.map f)) = _
    rw [without_map, forget_map f rest]; rfl

theorem forget_length : ∀ {rows out : List Row} (c : Chain rows out) {n m : Nat} {xs : List α}, c.Fits n m → xs.length = n →
    (c.forget xs).length = m
  | _, _, .done, _, _, _, h, hl => hl.trans h
  | _, _, .take i _ _ rest, _, _, xs, h, hl => forget_length rest h.2 (by
      have := length_without (y := xs) (hl ▸ h.1); omega)

theorem at0_map : ∀ (y : List Nat), (List.range y.length).map (at0 y) = y
  | [] => rfl
  | x :: y => by
    show (List.range (y.length + 1)).map (at0 (x :: y)) = x :: y
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg (x :: ·) (at0_map y)

/-- **What is left of a point is its numbers at the kept places**, in the original order. -/
theorem forget_eq_kept (c : Chain rows out) (y : List Nat) : c.forget y = (c.kept y.length).map (at0 y) := by
  unfold Chain.kept
  rw [← forget_map, at0_map]

/-! ## The equivalence -/

theorem lift_length : ∀ {rows out : List Row} (c : Chain rows out) {n m : Nat} {y : List Nat}, c.Fits n m → y.length = m → (c.lift y).length = n
  | _, _, .done, _, _, _, h, hl => hl.trans h.symm
  | _, _, .take i p _ rest, n, _, y, h, hl => by
    have hi := h.1
    have := lift_length rest h.2 hl
    show (insertAt i (p.witness (rest.lift y)) (rest.lift y)).length = n
    rw [length_insertAt (by omega), this]; omega

/-- Putting the hidden numbers back doesn't touch the visible ones. -/
theorem forget_lift : ∀ {rows out : List Row} (c : Chain rows out) {n m : Nat} {y : List Nat}, c.Fits n m → y.length = m → c.forget (c.lift y) = y
  | _, _, .done, _, _, _, _, _ => rfl
  | _, _, .take i p _ rest, _, _, y, h, hl => by
    have hi := h.1
    show rest.forget (without i (insertAt i (p.witness (rest.lift y)) (rest.lift y))) = y
    rw [without_insertAt (by rw [lift_length rest h.2 hl]; omega)]
    exact forget_lift rest h.2 hl

/-- **From the end to the start**: one step of the induction is step M29's common witness. -/
theorem lift_holds : ∀ {rows out : List Row} (c : Chain rows out) {y : List Nat}, Holds out y → Holds rows (c.lift y)
  | _, _, .done, _, h => h
  | _, _, .take _ p ok rest, _, h => (split_iff ok).mpr (p.at_witness (lift_holds rest h))

/-- **From the start to the end.** -/
theorem forget_holds : ∀ {rows out : List Row} (c : Chain rows out) {n m : Nat} {z : List Nat}, c.Fits n m → z.length = n → Holds rows z →
    Holds out (c.forget z)
  | _, _, .done, _, _, _, _, _, h => h
  | _, _, .take i _ ok rest, _, _, z, hf, hl, h => by
    have hi' : i < z.length := hl ▸ hf.1
    refine forget_holds rest hf.2 (by have := length_without hi'; omega) ((project_iff ok _).mpr ⟨at0 z i, ?_⟩)
    rw [insertAt_without hi']; exact h

/-- **The chain is exact**: its last rows hold at `y` exactly when `y` is the visible part of a solution of the first ones. -/
theorem visible_iff (c : Chain rows out) {n m : Nat} (hf : c.Fits n m) {y : List Nat} (hy : y.length = m) :
    Holds out y ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ c.forget z = y :=
  ⟨fun h => ⟨c.lift y, lift_length c hf hy, lift_holds c h, forget_lift c hf hy⟩, fun ⟨_, hl, h, e⟩ => e ▸ forget_holds c hf hl h⟩

/-- **Chains that keep the same unknowns have the same visible relation**, whatever their order and their last rows. -/
theorem same_visible (c : Chain rows out) (d : Chain rows out') {n m m' : Nat} (hc : c.Fits n m) (hd : d.Fits n m') (hk : c.kept n = d.kept n)
    {y : List Nat} (hy : y.length = m) : Holds out y ↔ Holds out' y := by
  have hm : m = m' := by
    rw [← forget_length c hc (List.length_range (n := n)), ← forget_length d hd (List.length_range (n := n))]
    exact congrArg List.length hk
  rw [visible_iff c hc hy, visible_iff d hd (hm ▸ hy)]
  have e : ∀ z : List Nat, z.length = n → c.forget z = d.forget z := fun z hz => by rw [forget_eq_kept, forget_eq_kept, hz, hk]
  exact ⟨fun ⟨z, hl, h, he⟩ => ⟨z, hl, h, (e z hl).symm.trans he⟩, fun ⟨z, hl, h, he⟩ => ⟨z, hl, h, (e z hl).trans he⟩⟩

/-- **No solution at the end, none at the start**, and the other way round. -/
theorem empty_iff (c : Chain rows out) {n m : Nat} (hf : c.Fits n m) :
    (∃ y : List Nat, y.length = m ∧ Holds out y) ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z :=
  ⟨fun ⟨y, hy, h⟩ => ⟨c.lift y, lift_length c hf hy, lift_holds c h⟩, fun ⟨z, hz, h⟩ => ⟨c.forget z, forget_length c hf hz, forget_holds c hf hz h⟩⟩

/-! ## The number of rows -/

/-- What one elimination leaves. -/
def leaves (p : Parts) : Nat := p.free.length + p.uppers.length + p.lowers.length * p.uppers.length

theorem project_length (p : Parts) : p.project.length = leaves p := by
  unfold Parts.project leaves
  rw [List.length_append, List.length_append]
  refine congrArg (p.free.length + p.uppers.length + ·) ?_
  induction p.lowers with
  | nil => exact (Nat.zero_mul _).symm
  | cons l ls ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The numbers of rows after each link. -/
def Chain.counts : {rows out : List Row} → Chain rows out → List Nat
  | _, _, .done => []
  | _, _, .take _ p _ rest => leaves p :: rest.counts

/-! ## The driver -/

/-- **Why a chain stops.** `at` is the original place of the unknown whose turn it was, and `after` the number of those that are out already. **None
of these says anything about the rows.** -/
inductive Stop where
  /-- It isn't one of the unknowns, or it is out already. -/
  | absent (at_ after : Nat)
  /-- A coefficient that step M29 doesn't support, in the rows of that moment. -/
  | unsupported (at_ after : Nat) (why : Unsupported)
  /-- The next rows would be more than the limit. -/
  | rows (at_ after needed : Nat)
  deriving DecidableEq, Repr

/-- A chain with its end. -/
structure Result (rows : List Row) where
  out : List Row
  chain : Chain rows out

/-- **The driver.** `names` has the original places of the unknowns that are still there, and `order` those that go, one after another. The coefficients
are checked again before each. -/
def go (limit : Nat) : (names order : List Nat) → (after : Nat) → (rows : List Row) → Except Stop (Result rows)
  | _, [], _, rows => .ok ⟨rows, .done⟩
  | names, x :: order, after, rows =>
    if x ∈ names then
      match ok : split (names.idxOf x) 0 rows with
      | .error why => .error (.unsupported x after why)
      | .ok p =>
        if leaves p ≤ limit then
          match go limit (names.erase x) order (after + 1) p.project with
          | .error s => .error s
          | .ok r => .ok ⟨r.out, .take (names.idxOf x) p ok r.chain⟩
        else .error (.rows x after (leaves p))
    else .error (.absent x after)

/-- For the rows of `n` unknowns. -/
def run (limit n : Nat) (order : List Nat) (rows : List Row) : Except Stop (Result rows) := go limit (List.range n) order 0 rows

/-- `erase` as an `if`. The library's lemmas on `erase` use choice, so the ones needed are here. -/
theorem erase_cons_if (x a : Nat) (xs : List Nat) : (a :: xs).erase x = if a = x then xs else a :: xs.erase x := by
  show (match a == x with | true => xs | false => a :: xs.erase x) = _
  by_cases e : a = x
  · rw [ite_eq_left e, beq_iff_eq.mpr e]
  · rw [ite_eq_right e, beq_false_of_ne e]

/-- The place of `x`, and its removal, are one step. -/
theorem without_idxOf : ∀ (x : Nat) (xs : List Nat), x ∈ xs →
    without (xs.idxOf x) xs = xs.erase x ∧ (xs.erase x).length + 1 = xs.length ∧ xs.idxOf x < xs.length
  | _, [], h => nomatch h
  | x, a :: xs, h => by
    rw [erase_cons_if, List.idxOf_cons]
    by_cases e : a = x
    · subst e; rw [ite_eq_left rfl, beq_iff_eq.mpr (rfl : a = a)]; exact ⟨rfl, rfl, Nat.succ_pos _⟩
    · have hx : x ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      obtain ⟨h1, h2, h3⟩ := without_idxOf x xs hx
      rw [ite_eq_right e, beq_false_of_ne e]
      exact ⟨congrArg (a :: ·) h1, congrArg Nat.succ h2, Nat.succ_lt_succ h3⟩

theorem erase_swap (a b : Nat) : ∀ xs : List Nat, (xs.erase a).erase b = (xs.erase b).erase a
  | [] => rfl
  | x :: xs => by
    rw [erase_cons_if a, erase_cons_if b]
    by_cases ha : x = a
    · by_cases hb : x = b
      · rw [ite_eq_left ha, ite_eq_left hb, ← ha, ← hb]
      · rw [ite_eq_left ha, ite_eq_right hb, erase_cons_if, ite_eq_left ha]
    · by_cases hb : x = b
      · rw [ite_eq_right ha, ite_eq_left hb, erase_cons_if, ite_eq_left hb]
      · rw [ite_eq_right ha, ite_eq_right hb, erase_cons_if, erase_cons_if, ite_eq_right ha, ite_eq_right hb, erase_swap a b xs]

theorem go_spec {limit : Nat} : ∀ {order names : List Nat} {after : Nat} {rows : List Row} {r : Result rows},
    go limit names order after rows = .ok r →
    r.chain.forget names = order.foldl List.erase names ∧ r.chain.Fits names.length (names.length - order.length) ∧ order.length ≤ names.length
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, rfl, Nat.zero_le _⟩
  | x :: order, names, after, rows, r, h => by
    unfold go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · rename_i r' hr
            cases h
            obtain ⟨h1, h2, h3⟩ := go_spec hr
            obtain ⟨hw, hl, hp⟩ := without_idxOf x names hx
            have hl : (names.erase x).length = names.length - 1 := by omega
            rw [hl] at h2 h3
            refine ⟨?_, ⟨hp, ?_⟩, by rw [List.length_cons]; omega⟩
            · show r'.chain.forget (without (names.idxOf x) names) = _
              rw [hw]; exact h1
            · rw [List.length_cons, show names.length - (order.length + 1) = names.length - 1 - order.length by omega]; exact h2
        · cases h
    · cases h

variable {limit n : Nat} {order order' : List Nat} {r : Result rows} {r' : Result rows}

/-- **What is kept**: the original places without those that went, in the original order. -/
theorem run_kept (h : run limit n order rows = .ok r) : r.chain.kept n = order.foldl List.erase (List.range n) := (go_spec h).1

theorem run_fits (h : run limit n order rows = .ok r) : r.chain.Fits n (n - order.length) := by
  have := (go_spec h).2.1
  rwa [List.length_range] at this

/-- **The driver is exact.** -/
theorem run_iff (h : run limit n order rows = .ok r) {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ (r.chain.kept n).map (at0 z) = y := by
  rw [visible_iff r.chain (run_fits h) hy]
  exact ⟨fun ⟨z, hl, hz, e⟩ => ⟨z, hl, hz, by rw [← e, forget_eq_kept, hl]⟩, fun ⟨z, hl, hz, e⟩ => ⟨z, hl, hz, by rw [forget_eq_kept, hl, e]⟩⟩

theorem go_counts {limit : Nat} : ∀ {order names : List Nat} {after : Nat} {rows : List Row} {r : Result rows},
    go limit names order after rows = .ok r → ∀ k ∈ r.chain.counts, k ≤ limit
  | [], _, _, _, _, h => by cases h; exact fun _ h => nomatch h
  | x :: order, names, after, rows, r, h => by
    unfold go at h
    split at h
    · split at h
      · cases h
      · split at h
        · rename_i hp
          split at h
          · cases h
          · rename_i hr
            cases h
            intro k hk
            cases hk with
            | head => exact hp
            | tail _ hk => exact go_counts hr k hk
        · cases h
    · cases h

/-- **No list of rows was longer than the limit.** The size is computed before the rows are made. -/
theorem run_counts (h : run limit n order rows = .ok r) : ∀ k ∈ r.chain.counts, k ≤ limit := go_counts h

theorem erase_all_perm {xs ys : List Nat} (h : xs.Perm ys) : ∀ names : List Nat, xs.foldl List.erase names = ys.foldl List.erase names := by
  induction h with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => ih _
  | swap a b l => exact fun names => congrArg (l.foldl List.erase) (erase_swap b a names)
  | trans _ _ h1 h2 => exact fun names => (h1 names).trans (h2 names)

/-- **The order makes no difference to the visible relation**, where the driver comes to the end in both, with any limits. -/
theorem run_perm {limit' : Nat} (hp : order.Perm order') (h : run limit n order rows = .ok r) (h' : run limit' n order' rows = .ok r') {y : List Nat}
    (hy : y.length = n - order.length) : Holds r.out y ↔ Holds r'.out y :=
  same_visible r.chain r'.chain (run_fits h) (run_fits h') (by rw [run_kept h, run_kept h', erase_all_perm hp]) hy

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValueAnswer (reachOk_sound)

section Term

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The values of the term, from the last rows**, in step M29's grammar, where the first unknown is the result and stays. With no other unknown left this is a
test of one number. **No unknown needs an upper bound**, and neither do the values. -/
theorem derives_iff_visible (hf : FirstResult ρ e = true) {r : Result (rowsOf (system (numIx ρ) 0 e).2)}
    (h : run limit (system (numIx ρ) 0 e).1 order (rowsOf (system (numIx ρ) 0 e).2) = .ok r) (hk : (r.chain.kept (system (numIx ρ) 0 e).1).head? = some 0)
    {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) :
    Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 1 = (system (numIx ρ) 0 e).1 - order.length ∧ Holds r.out (m :: ys) := by
  obtain ⟨ks, hks⟩ : ∃ ks, r.chain.kept (system (numIx ρ) 0 e).1 = 0 :: ks := by
    cases hc : r.chain.kept (system (numIx ρ) 0 e).1 with
    | nil => rw [hc] at hk; cases hk
    | cons k ks => rw [hc] at hk; cases hk; exact ⟨ks, rfl⟩
  constructor
  · intro hd
    obtain ⟨y, m', h1, h2, -, h3, h4⟩ := equation_sol (Under.zero ρ) hv hd (first_result hf).2
    rw [hm] at h3; cases h3
    rw [dot_first_only] at h4
    have hl : ((0 :: ks).map (at0 y)).length = (system (numIx ρ) 0 e).1 - order.length := by
      rw [List.length_map, ← hks]; exact forget_length r.chain (run_fits h) List.length_range
    refine ⟨ks.map (at0 y), hl, ?_⟩
    have := (run_iff h hl).mpr ⟨y, h1, rowsOf_holds.mpr h2, by rw [hks]⟩
    rwa [List.map_cons, show at0 y 0 = m by omega] at this
  · rintro ⟨ys, hl, h1⟩
    obtain ⟨z, hz, hh, he⟩ := (run_iff h (y := m :: ys) hl).mp h1
    rw [hks, List.map_cons] at he
    exact (reachOk_sound (reachOk_of_first hf hm hz (rowsOf_holds.mp hh) (List.cons.inj he).1)).derives

end Term

end Cleap.Bridge.M35Chain
