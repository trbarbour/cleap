import Cleap.Bridge.M35Chain

/-!
# Cleap.Bridge.M43Order: an order of elimination, found by looking ahead (step M43, an experiment)

doc/TASK-LEAN-AFTER-625.md M43; doc/reports/REPORT-M43.md. Step M35 takes several hidden unknowns out in an order that it is given. It can be refused in
one order and come to the end in another. Here the order is searched for. **Step M35's driver is used as it is, and an order that is found is an order for
which it comes to the end.** No rule and no table reads this module.

* `look`: the hidden unknowns that can go now, with what each leaves, and how many can't, by the two reasons.
* `Policy`: which of them comes first. `inOrder` and `fewest`. A policy only sorts, and that is part of its type.
* `Reach`: whether only the first is tried (`one`, greedy) or, after a dead end, the others too (`all`).
* `search`: the orders one after another, with a limit on the links that are tried. Unknowns keep their original places as names.
* `find`: the answer with step M35's chain. `find_iff`, `find_agree`: **the last rows are exact, and the policy makes no difference to them as a
  relation.** `find_solution`: the hidden numbers that are put back give a solution of the original rows, and that is all that is claimed for them.
* `find_exhausted`: where `all` tried everything, step M35 refuses every order within the limit on rows. If no unknown was refused for its rows, that holds
  for every limit. **It says nothing about the rows themselves.**
-/

namespace Cleap.Bridge.M43Order

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop Reply
open Cleap.Bridge.M35Chain

/-! ## What can go now -/

/-- An unknown that can go now, by its original place, and the rows by its coefficient. -/
structure Cand where
  name : Nat
  parts : Parts

/-- What can go, and the numbers of unknowns that can't: for a coefficient, and for too many rows. -/
structure Look where
  cands : List Cand
  unsupported : Nat
  wide : Nat

/-- One more unknown, with step M29's reply for it. -/
def Look.add (limit x : Nat) (l : Look) : Except Unsupported Parts → Look
  | .error _ => { l with unsupported := l.unsupported + 1 }
  | .ok p => if leaves p ≤ limit then { l with cands := ⟨x, p⟩ :: l.cands } else { l with wide := l.wide + 1 }

/-- **Each hidden unknown is tried on the rows of this moment.** `names` has the original places of all unknowns that are still there. -/
def look (limit : Nat) (names : List Nat) (rows : List Row) : List Nat → Look
  | [] => ⟨[], 0, 0⟩
  | x :: xs => (look limit names rows xs).add limit x (split (names.idxOf x) 0 rows)

/-- What makes an unknown one that can go. -/
def Cand.Ready (limit : Nat) (names : List Nat) (rows : List Row) (c : Cand) : Prop := split (names.idxOf c.name) 0 rows = .ok c.parts ∧ leaves c.parts ≤ limit

theorem look_ready {limit : Nat} {names : List Nat} {rows : List Row} : ∀ {hidden : List Nat}, ∀ c ∈ (look limit names rows hidden).cands,
    c.name ∈ hidden ∧ c.Ready limit names rows
  | [], _, h => nomatch h
  | x :: xs, c, h => by
    have ih : c ∈ (look limit names rows xs).cands → c.name ∈ x :: xs ∧ c.Ready limit names rows := fun h => (look_ready c h).imp (.tail _) id
    rw [look] at h
    cases hs : split (names.idxOf x) 0 rows with
    | error _ => rw [hs] at h; exact ih h
    | ok p =>
      rw [hs, Look.add] at h
      by_cases hl : leaves p ≤ limit
      · rw [ite_eq_left hl] at h
        cases h with
        | head => exact ⟨.head _, hs, hl⟩
        | tail _ h => exact ih h
      · rw [ite_eq_right hl] at h; exact ih h

/-- **None is left out**: an unknown that step M29 supports is among those that can go, unless it was counted as leaving too many rows. -/
theorem look_all {limit : Nat} {names : List Nat} {rows : List Row} : ∀ {hidden : List Nat}, ∀ x ∈ hidden, ∀ p, split (names.idxOf x) 0 rows = .ok p →
    (leaves p ≤ limit ∧ ⟨x, p⟩ ∈ (look limit names rows hidden).cands) ∨ (limit < leaves p ∧ (look limit names rows hidden).wide ≠ 0)
  | x :: xs, y, h, p, hp => by
    rw [look]
    cases h with
    | head =>
      rw [hp, Look.add]
      by_cases hl : leaves p ≤ limit
      · rw [ite_eq_left hl]; exact .inl ⟨hl, .head _⟩
      · rw [ite_eq_right hl]; exact .inr ⟨Nat.lt_of_not_le hl, Nat.succ_ne_zero _⟩
    | tail _ h =>
      have ih := look_all (limit := limit) y h p hp
      cases split (names.idxOf x) 0 rows with
      | error _ => exact ih
      | ok q =>
        rw [Look.add]
        by_cases hl : leaves q ≤ limit
        · rw [ite_eq_left hl]; exact ih.imp (fun h => ⟨h.1, .tail _ h.2⟩) id
        · rw [ite_eq_right hl]; exact ih.imp id fun h => ⟨h.1, Nat.succ_ne_zero _⟩

/-! ## Policies -/

/-- **Which unknown comes first.** A policy can't leave one out or bring one in. -/
structure Policy where
  sort : List Cand → List Cand
  same : ∀ cs c, c ∈ sort cs ↔ c ∈ cs

/-- As the hidden unknowns were given. -/
def inOrder : Policy := ⟨id, fun _ _ => Iff.rfl⟩

def insert (c : Cand) : List Cand → List Cand
  | [] => [c]
  | d :: ds => if leaves c.parts ≤ leaves d.parts then c :: d :: ds else d :: insert c ds

theorem mem_insert {b c : Cand} : ∀ {ds : List Cand}, b ∈ insert c ds ↔ b = c ∨ b ∈ ds
  | [] => List.mem_cons
  | d :: ds => by
    unfold insert
    by_cases h : leaves c.parts ≤ leaves d.parts
    · rw [ite_eq_left h]; exact List.mem_cons
    · rw [ite_eq_right h, List.mem_cons, mem_insert, List.mem_cons]
      exact ⟨fun h => h.elim (.inr ∘ .inl) fun h => h.elim .inl (.inr ∘ .inr), fun h => h.elim (.inr ∘ .inl) fun h => h.elim .inl (.inr ∘ .inr)⟩

/-- The one that leaves the fewest rows first. Where two leave as many, the one that was given first. -/
def fewest : Policy := ⟨fun cs => cs.foldr insert [], fun cs c => by
  induction cs with
  | nil => exact Iff.rfl
  | cons d ds ih => show c ∈ insert d (ds.foldr insert []) ↔ _; rw [mem_insert, ih, List.mem_cons]⟩

/-- How much is tried. -/
inductive Reach where
  /-- The first unknown by the policy, and no other. -/
  | one
  /-- After a dead end the next one. -/
  | all
  deriving DecidableEq, Repr

def Reach.of : Reach → List Cand → List Cand
  | .one, cs => cs.take 1
  | .all, cs => cs

theorem Reach.of_mem {t : Reach} {cs : List Cand} {c : Cand} (h : c ∈ t.of cs) : c ∈ cs := by
  cases t with
  | one => exact List.mem_of_mem_take h
  | all => exact h

/-! ## The search -/

/-- **What comes out.** None of these says anything about the rows. -/
inductive Found where
  | order (xs : List Nat)
  /-- Everything that the reach allows was tried. The numbers count the unknowns that couldn't go, at every point of the search: for a coefficient, and for
  too many rows. -/
  | dead (unsupported wide : Nat)
  /-- The links were used up. -/
  | links
  deriving DecidableEq, Repr

/-- The candidates one after another, with what is done after each. The number is the links that may still be tried. -/
def tries (f : Cand → Nat → Found × Nat) (u w : Nat) : List Cand → Nat → Found × Nat
  | [], left => (.dead u w, left)
  | _ :: _, 0 => (.links, 0)
  | c :: cs, left + 1 => match f c left with
    | (.order xs, l) => (.order (c.name :: xs), l)
    | (.links, l) => (.links, l)
    | (.dead u' w', l) => tries f (u + u') (w + w') cs l

/-- **The search**, for `k` hidden unknowns. The rows after each link are step M29's. -/
def search (pol : Policy) (t : Reach) (limit : Nat) : (k : Nat) → (names hidden : List Nat) → (rows : List Row) → (left : Nat) → Found × Nat
  | 0, _, _, _, left => (.order [], left)
  | k + 1, names, hidden, rows, left =>
    let l := look limit names rows hidden
    tries (fun c left => search pol t limit k (names.erase c.name) (hidden.erase c.name) c.parts.project left) l.unsupported l.wide (t.of (pol.sort l.cands)) left

theorem tries_order {f : Cand → Nat → Found × Nat} : ∀ {cs : List Cand} {u w left l : Nat} {xs : List Nat}, tries f u w cs left = (.order xs, l) →
    ∃ c ∈ cs, ∃ (ys : List Nat) (left' l' : Nat), xs = c.name :: ys ∧ f c left' = (.order ys, l')
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, _, _, 0, _, _, h => by cases h
  | c :: cs, u, w, left + 1, l, xs, h => by
    rw [tries] at h
    split at h
    · rename_i ys l' hf; cases h; exact ⟨c, .head _, ys, left, _, rfl, hf⟩
    · cases h
    · obtain ⟨d, hd, h⟩ := tries_order h; exact ⟨d, .tail _ hd, h⟩

theorem tries_dead {f : Cand → Nat → Found × Nat} : ∀ {cs : List Cand} {u w left l u' w' : Nat}, tries f u w cs left = (.dead u' w', l) →
    w ≤ w' ∧ ∀ c ∈ cs, ∃ (from_ to_ a b : Nat), f c from_ = (.dead a b, to_) ∧ b ≤ w'
  | [], _, _, _, _, _, _, h => by cases h; exact ⟨Nat.le_refl _, nofun⟩
  | _ :: _, _, _, 0, _, _, _, h => by cases h
  | c :: cs, u, w, left + 1, l, u', w', h => by
    rw [tries] at h
    split at h
    · cases h
    · cases h
    · rename_i a b l' hf
      obtain ⟨h1, h2⟩ := tries_dead h
      exact ⟨by omega, List.forall_mem_cons.mpr ⟨⟨left, l', a, b, hf, by omega⟩, h2⟩⟩

/-! ## The search and step M35's driver -/

theorem mem_erase_ne {x y : Nat} (hn : y ≠ x) : ∀ {xs : List Nat}, y ∈ xs → y ∈ xs.erase x
  | a :: xs, h => by
    rw [erase_cons_if]
    cases h with
    | head => rw [ite_eq_right hn]; exact .head _
    | tail _ h =>
      by_cases e : a = x
      · rw [ite_eq_left e]; exact h
      · rw [ite_eq_right e]; exact .tail _ (mem_erase_ne hn h)

theorem perm_erase {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → xs.Perm (x :: xs.erase x)
  | a :: xs, h => by
    rw [erase_cons_if]
    by_cases e : a = x
    · rw [ite_eq_left e, e]
    · rw [ite_eq_right e]
      exact ((perm_erase ((List.mem_cons.mp h).resolve_left (Ne.symm e))).cons a).trans (.swap x a _)

/-- The hidden unknowns are among those that are there, and none is named twice. -/
structure Places (names hidden : List Nat) : Prop where
  once : hidden.Nodup
  there : ∀ x ∈ hidden, x ∈ names

theorem Places.erase {names hidden : List Nat} (h : Places names hidden) {x : Nat} (hx : x ∈ hidden) : Places (names.erase x) (hidden.erase x) := by
  have hp := perm_erase hx
  have hn := List.nodup_cons.mp (hp.nodup h.once)
  exact ⟨hn.2, fun y hy => mem_erase_ne (fun e => hn.1 (by cases e; exact hy)) (h.there y (hp.mem_iff.mpr (.tail _ hy)))⟩

theorem erase_length {x : Nat} {xs : List Nat} (h : x ∈ xs) {k : Nat} (hl : xs.length = k + 1) : (xs.erase x).length = k :=
  Nat.succ.inj ((without_idxOf x xs h).2.1.trans hl)

/-- One link of step M35's driver, and the rest. -/
theorem go_cons {limit : Nat} {names order : List Nat} {x after : Nat} {rows : List Row} :
    (∃ r, go limit names (x :: order) after rows = .ok r) ↔
      x ∈ names ∧ ∃ p, split (names.idxOf x) 0 rows = .ok p ∧ leaves p ≤ limit ∧ ∃ r, go limit (names.erase x) order (after + 1) p.project = .ok r := by
  constructor
  · rintro ⟨r, h⟩
    unfold go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p hp
        split at h
        · rename_i hl
          split at h
          · cases h
          · rename_i r' hr; exact ⟨hx, p, hp, hl, r', hr⟩
        · cases h
    · cases h
  · rintro ⟨hx, p, hp, hl, r, hr⟩
    unfold go
    rw [ite_eq_left hx]
    split
    · rename_i h; rw [hp] at h; cases h
    · rename_i q hq
      rw [hp] at hq; cases hq
      rw [ite_eq_left hl, hr]
      exact ⟨_, rfl⟩

/-- **An order that is found is an order of the hidden unknowns, and step M35 comes to the end with it.** -/
theorem search_order {pol : Policy} {t : Reach} {limit : Nat} : ∀ {k : Nat} {names hidden : List Nat} {rows : List Row} {left l : Nat} {xs : List Nat},
    hidden.length = k → Places names hidden → search pol t limit k names hidden rows left = (.order xs, l) →
    xs.Perm hidden ∧ ∀ after, ∃ r, go limit names xs after rows = .ok r
  | 0, _, hidden, _, _, _, _, hk, _, h => by cases h; cases List.eq_nil_of_length_eq_zero hk; exact ⟨.nil, fun _ => ⟨_, rfl⟩⟩
  | k + 1, names, hidden, rows, left, l, xs, hk, hp, h => by
    obtain ⟨c, hc, ys, _, _, rfl, hs⟩ := tries_order h
    obtain ⟨hx, h1, h2⟩ := look_ready c ((pol.same _ _).mp (Reach.of_mem hc))
    obtain ⟨h3, h4⟩ := search_order (erase_length hx hk) (hp.erase hx) hs
    exact ⟨(h3.cons _).trans (perm_erase hx).symm, fun after => go_cons.mpr ⟨hp.there _ hx, c.parts, h1, h2, h4 _⟩⟩

/-- **After a full search without a result every order is refused**: within the limit on rows, and with any limit if no unknown was refused for its rows. -/
theorem search_dead {pol : Policy} {limit : Nat} : ∀ {k : Nat} {names hidden : List Nat} {rows : List Row} {left l u w : Nat},
    hidden.length = k → search pol .all limit k names hidden rows left = (.dead u w, l) → ∀ {limit' : Nat}, limit' ≤ limit ∨ w = 0 →
    ∀ {order : List Nat} {after : Nat}, order.Perm hidden → ¬ ∃ r, go limit' names order after rows = .ok r
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by cases h
  | k + 1, names, hidden, rows, left, l, u, w, hk, h, limit', hw, order, after, ho => by
    obtain ⟨h1, h2⟩ := tries_dead h
    cases order with
    | nil => rw [← ho.length_eq] at hk; cases hk
    | cons x order =>
      intro hr
      obtain ⟨-, p, hp, hl, hr⟩ := go_cons.mp hr
      have hx : x ∈ hidden := ho.mem_iff.mp (.head _)
      rcases look_all (limit := limit) x hx p hp with ⟨-, hc⟩ | ⟨h3, h4⟩
      · obtain ⟨_, _, _, b, hs, hb⟩ := h2 _ ((pol.same _ _).mpr hc)
        exact search_dead (erase_length hx hk) hs (hw.imp id fun e => by omega) (ho.trans (perm_erase hx)).cons_inv hr
      · rcases hw with hw | hw <;> omega

/-! ## The answer -/

/-- **An order with step M35's result for it**, or why there is none. The reasons say nothing about the rows. -/
inductive Answer (limit n : Nat) (hidden : List Nat) (rows : List Row) where
  | chain (order : List Nat) (perm : order.Perm hidden) (r : Result rows) (ok : run limit n order rows = .ok r)
  /-- Everything within the reach was tried. The numbers are those of `Found.dead`. -/
  | exhausted (unsupported wide : Nat)
  | links
  /-- A hidden unknown isn't one of the `n`, or is named twice. -/
  | places

/-- The result of a reply that isn't an error. -/
def resultOf {ε α : Type} : (r : Except ε α) → (∃ a, r = .ok a) → { a : α // r = .ok a }
  | .ok a, _ => ⟨a, rfl⟩
  | .error _, h => absurd h nofun

/-- **The unknowns `hidden` out of the rows of `n` unknowns**, with at most `links` links tried. The second number is how many were. -/
def find (pol : Policy) (t : Reach) (limit links n : Nat) (hidden : List Nat) (rows : List Row) : Answer limit n hidden rows × Nat :=
  if hp : hidden.Nodup ∧ ∀ x ∈ hidden, x < n then
    match h : search pol t limit hidden.length (List.range n) hidden rows links with
    | (.order xs, l) =>
      have hs := search_order rfl ⟨hp.1, fun x hx => List.mem_range.mpr (hp.2 x hx)⟩ h
      let r := resultOf (run limit n xs rows) (hs.2 0)
      (.chain xs hs.1 r.1 r.2, links - l)
    | (.dead u w, l) => (.exhausted u w, links - l)
    | (.links, l) => (.links, links - l)
  else (.places, 0)

variable {pol : Policy} {limit links n : Nat} {hidden : List Nat} {rows : List Row}

/-- **The last rows are exact**, by step M35: they hold at `y` exactly when `y` is the visible part of a solution of the original rows. -/
theorem find_iff {order : List Nat} (hp : order.Perm hidden) {r : Result rows} (h : run limit n order rows = .ok r) {y : List Nat}
    (hy : y.length = n - hidden.length) : Holds r.out y ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ (r.chain.kept n).map (at0 z) = y :=
  run_iff h (by rw [hp.length_eq]; exact hy)

/-- **Every policy finds the same relation**, with any limits. So the choice of the order needs no trust. -/
theorem find_agree {limit' : Nat} {order order' : List Nat} (hp : order.Perm hidden) (hp' : order'.Perm hidden) {r r' : Result rows}
    (h : run limit n order rows = .ok r) (h' : run limit' n order' rows = .ok r') {y : List Nat} (hy : y.length = n - hidden.length) :
    Holds r.out y ↔ Holds r'.out y := run_perm (hp.trans hp'.symm) h h' (by rw [hp.length_eq]; exact hy)

/-- **What is claimed for the hidden numbers**: put back, they make a solution of the original rows with the visible part `y`. Another order may find others.
-/
theorem find_solution {order : List Nat} (hp : order.Perm hidden) {r : Result rows} (h : run limit n order rows = .ok r) {y : List Nat}
    (hy : y.length = n - hidden.length) (ho : Holds r.out y) : (r.chain.lift y).length = n ∧ Holds rows (r.chain.lift y) ∧ r.chain.forget (r.chain.lift y) = y := by
  have hy : y.length = n - order.length := by rw [hp.length_eq]; exact hy
  exact ⟨lift_length r.chain (run_fits h) hy, lift_holds r.chain ho, forget_lift r.chain (run_fits h) hy⟩

/-- **What a full search without a result says**: step M35 refuses every order. With no refusal for the number of rows, a higher limit doesn't help. -/
theorem find_exhausted {u w l : Nat} (h : find pol .all limit links n hidden rows = (.exhausted u w, l)) {limit' : Nat} (hw : limit' ≤ limit ∨ w = 0)
    {order : List Nat} (hp : order.Perm hidden) : ¬ ∃ r, run limit' n order rows = .ok r := by
  unfold find at h
  split at h
  · split at h
    · cases h
    · rename_i hs; cases h; exact search_dead rfl hs hw hp
    · cases h
  · cases h

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

/-- **The values of a term whose result is the first unknown**, from the last rows for the order that was found. This is step M35's theorem. No hidden number
is mentioned, so it doesn't matter which ones are put back. -/
theorem find_values {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (hf : FirstResult ρ e = true) {order : List Nat} (hp : order.Perm hidden)
    {r : Result (rowsOf (system (numIx ρ) 0 e).2)} (h : run limit (system (numIx ρ) 0 e).1 order (rowsOf (system (numIx ρ) 0 e).2) = .ok r)
    (hk : (r.chain.kept (system (numIx ρ) 0 e).1).head? = some 0) {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) :
    Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 1 = (system (numIx ρ) 0 e).1 - hidden.length ∧ Holds r.out (m :: ys) := by
  rw [← hp.length_eq]; exact derives_iff_visible hf h hk hv hm

end Cleap.Bridge.M43Order
