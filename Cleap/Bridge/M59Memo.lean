import Cleap.Bridge.M43Order

/-!
# Cleap.Bridge.M59Memo: the search for an order remembers what failed (step M59, an experiment)

doc/TASK-LEAN-AFTER-692.md M59; doc/reports/REPORT-M59.md. Step M43 tries the hidden unknowns in all orders. Different orders of the same unknowns often lead to
the same rows, and what is below them is then searched again. Here a part of the search that was gone through without a result is remembered.
**No rule and no table reads this module.**

* `Hopeless`: step M35 refuses every order, within a limit on rows, or with any limit where no unknown was refused for its rows.
* `Entry`: a remembered failure **with the proof of it**. So neither a stop at the limit on links nor a result can be remembered.
* `Entry.fits`: when an entry says something of the present rows. It compares the places of all unknowns, the hidden ones, and all the rows. The limit on rows may be
  another one only where that makes no difference.
* `go_perm`: **the order of the rows makes no difference to a failure.** So a `Compare` may take two lists for the same that differ in
  their order. Nothing else is left out.
* `search`: step M43's full search with a memory. Its reply carries its proof, so a wrong memory can't lead to a wrong reply.
* `search_same`: **where step M43 comes to an answer, this search comes to the same one**, with at least as many links left, whatever is remembered.
* `find`: the answer in step M43's form. The memory comes out again, for the next search.
-/

namespace Cleap.Bridge.M59Memo

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop Reply
open Cleap.Bridge.M35Chain
open Cleap.Bridge.M43Order hiding search find tries Answer

/-! ## The order of the rows -/

/-- The row without the unknown at `i`, if its coefficient there is `c`. -/
def pick (i : Nat) (c : Int) (r : Row) : Option Row := if cAt r.1 i = c then some (without i r.1, r.2) else none

def parts (i : Nat) (rows : List Row) : Parts := ⟨rows.filterMap (pick i 0), rows.filterMap (pick i (-1)), rows.filterMap (pick i 1)⟩

theorem pick_yes {i : Nat} {c : Int} {r : Row} {rows : List Row} (h : cAt r.1 i = c) :
    (r :: rows).filterMap (pick i c) = (without i r.1, r.2) :: rows.filterMap (pick i c) := by
  rw [List.filterMap_cons, pick, ite_eq_left h]

theorem pick_no {i : Nat} {c : Int} {r : Row} {rows : List Row} (h : ¬ cAt r.1 i = c) : (r :: rows).filterMap (pick i c) = rows.filterMap (pick i c) := by
  rw [List.filterMap_cons, pick, ite_eq_right h]

/-- **What step M29's `split` does**, without its walk: it wants 0, 1 or -1 in each row, and then it picks the rows. -/
theorem split_iff_parts {i : Nat} : ∀ {rows : List Row} {j : Nat} {p : Parts},
    split i j rows = .ok p ↔ (∀ r ∈ rows, cAt r.1 i = 0 ∨ cAt r.1 i = -1 ∨ cAt r.1 i = 1) ∧ p = parts i rows
  | [], _, _ => ⟨fun h => by cases h; exact ⟨nofun, rfl⟩, fun h => by rw [h.2]; rfl⟩
  | r :: rows, j, p => by
    have ih : ∀ q, split i (j + 1) rows = .ok q ↔ _ := fun q => split_iff_parts
    have key : ∀ f : Parts → Parts, (cAt r.1 i = 0 ∨ cAt r.1 i = -1 ∨ cAt r.1 i = 1) → parts i (r :: rows) = f (parts i rows) →
        ((split i (j + 1) rows).map f = .ok p ↔ (∀ s ∈ r :: rows, cAt s.1 i = 0 ∨ cAt s.1 i = -1 ∨ cAt s.1 i = 1) ∧ p = parts i (r :: rows)) := fun f h0 hf => by
      rw [List.forall_mem_cons, hf]
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := map_ok h
        obtain ⟨h1, rfl⟩ := (ih q).mp hq
        exact ⟨⟨h0, h1⟩, rfl⟩
      · rintro ⟨⟨-, h1⟩, rfl⟩
        rw [(ih _).mpr ⟨h1, rfl⟩]; rfl
    unfold split
    dsimp only
    split
    · rename_i h
      refine key _ (.inl h) ?_
      unfold parts
      rw [pick_yes h, pick_no (by omega), pick_no (by omega)]
    · split
      · rename_i h
        refine key _ (.inr (.inl h)) ?_
        unfold parts
        rw [pick_yes h, pick_no (by omega), pick_no (by omega)]
      · split
        · rename_i h
          refine key _ (.inr (.inr h)) ?_
          unfold parts
          rw [pick_yes h, pick_no (by omega), pick_no (by omega)]
        · rename_i h1 h2 h3
          refine ⟨nofun, fun h => ?_⟩
          rcases h.1 r (.head _) with h | h | h <;> contradiction

theorem flatMap_perm {α β : Type} {f g : α → List β} (h : ∀ a, (f a).Perm (g a)) : ∀ xs : List α, (xs.flatMap f).Perm (xs.flatMap g)
  | [] => .nil
  | x :: xs => by rw [List.flatMap_cons, List.flatMap_cons]; exact (h x).append (flatMap_perm h xs)

/-- What is left after an unknown goes, for the same rows in another order. -/
theorem parts_perm {i : Nat} {rows rows' : List Row} (h : rows.Perm rows') : (parts i rows).project.Perm (parts i rows').project :=
  ((h.filterMap _).append (h.filterMap _)).append
    ((List.Perm.flatMap_right _ (h.filterMap _)).trans (flatMap_perm (fun l => (h.filterMap _).map (meet l)) _))

/-- **Step M35's driver comes to the end for the same rows in any order.** -/
theorem go_perm {limit : Nat} : ∀ {order names : List Nat} {rows rows' : List Row} {after : Nat}, rows.Perm rows' →
    (∃ r, go limit names order after rows = .ok r) → ∃ r, go limit names order after rows' = .ok r
  | [], _, _, _, _, _, _ => ⟨_, rfl⟩
  | x :: order, names, rows, rows', after, h, hr => by
    obtain ⟨hx, p, hp, hl, hr⟩ := go_cons.mp hr
    obtain ⟨h1, rfl⟩ := split_iff_parts.mp hp
    refine go_cons.mpr ⟨hx, _, split_iff_parts.mpr ⟨fun r hr => h1 r (h.mem_iff.mpr hr), rfl⟩, ?_, go_perm (parts_perm h) hr⟩
    rw [← project_length] at hl ⊢
    rwa [← (parts_perm h).length_eq]

/-! ## What is remembered -/

/-- **No order works**, within the limit on rows, or with any limit if none was refused for its rows (`wide` says that one was). It says nothing about the rows. -/
def Hopeless (limit : Nat) (wide : Bool) (names hidden : List Nat) (rows : List Row) : Prop :=
  ∀ limit', limit' ≤ limit ∨ wide = false → ∀ order after, order.Perm hidden → ¬ ∃ r, go limit' names order after rows = .ok r

theorem Hopeless.perm {limit : Nat} {wide : Bool} {names hidden : List Nat} {rows rows' : List Row} (h : Hopeless limit wide names hidden rows)
    (hp : rows.Perm rows') : Hopeless limit wide names hidden rows' := fun l hl o a ho hr => h l hl o a ho (go_perm hp.symm hr)

/-- **A failure, with the proof of it.** -/
structure Entry where
  limit : Nat
  wide : Bool
  /-- The original places of the unknowns that are still there, and of those that are still to go. -/
  names : List Nat
  hidden : List Nat
  rows : List Row
  hopeless : Hopeless limit wide names hidden rows
  /-- The mark of the rows. Nothing is claimed for it. -/
  mark : Nat

/-- **How the rows of two moments are compared.** By its type it can only take rows for the same that are the same but for their order. -/
structure Compare where
  /-- A number that is compared first. It isn't trusted: where it differs for the same rows, a failure is only searched again. -/
  mark : List Row → Nat
  same : List Row → List Row → Bool
  sound : ∀ {rows rows' : List Row}, same rows rows' = true → rows.Perm rows'

def markInt (h : Nat) (c : Int) : Nat := (h * 31 + 2 * c.natAbs + (if c < 0 then 1 else 0)) % 2147483647

def markRow (r : Row) : Nat := markInt (r.1.foldl markInt 7) r.2

/-- Row by row. -/
def asIs : Compare := ⟨fun rows => rows.foldl (fun h r => (h * 31 + markRow r) % 2147483647) 7, fun rows rows' => decide (rows = rows'), fun h => by
  cases of_decide_eq_true h; exact .refl _⟩

/-- The rows without `r`, once, if it is there. -/
def remove (r : Row) : List Row → Option (List Row)
  | [] => none
  | s :: ss => if r = s then some ss else (remove r ss).map (s :: ·)

theorem remove_perm {r : Row} : ∀ {ss ts : List Row}, remove r ss = some ts → (r :: ts).Perm ss
  | [], _, h => nomatch h
  | s :: ss, ts, h => by
    unfold remove at h
    split at h
    · rename_i e; cases h; rw [e]
    · cases hr : remove r ss with
      | none => rw [hr] at h; cases h
      | some us => rw [hr] at h; cases h; exact (List.Perm.swap s r us).trans ((remove_perm hr).cons s)

/-- The same rows, each as often, in any order. -/
def sameRows : List Row → List Row → Bool
  | [], [] => true
  | [], _ :: _ => false
  | r :: rows, rows' => match remove r rows' with
    | some rest => sameRows rows rest
    | none => false

theorem sameRows_perm : ∀ {rows rows' : List Row}, sameRows rows rows' = true → rows.Perm rows'
  | [], [], _ => .nil
  | [], _ :: _, h => nomatch h
  | r :: rows, rows', h => by
    unfold sameRows at h
    split at h
    · rename_i hr; exact ((sameRows_perm h).cons r).trans (remove_perm hr)
    · cases h

/-- In any order. -/
def anyOrder : Compare := ⟨fun rows => rows.foldl (fun h r => h + markRow r) 0, sameRows, sameRows_perm⟩

/-- **Whether an entry is about this moment**: the same unknowns, the same rows, and a limit that isn't higher, unless the limit was no reason. The marks are
compared first, and the rows last. -/
def Entry.fits (cmp : Compare) (e : Entry) (limit : Nat) (names hidden : List Nat) (rows : List Row) (mark : Nat) : Bool :=
  if e.mark = mark then if e.names = names then if e.hidden = hidden then if limit ≤ e.limit ∨ e.wide = false then cmp.same e.rows rows
  else false else false else false else false

theorem Entry.sound {cmp : Compare} {e : Entry} {limit mark : Nat} {names hidden : List Nat} {rows : List Row} (h : e.fits cmp limit names hidden rows mark = true) :
    Hopeless limit e.wide names hidden rows := by
  unfold Entry.fits at h
  split at h
  case isFalse => cases h
  split at h
  case isFalse => cases h
  rename_i e1
  split at h
  case isFalse => cases h
  rename_i e2
  split at h
  case isFalse => cases h
  rename_i h1
  cases e1; cases e2
  refine Hopeless.perm (fun l hl => e.hopeless l (hl.elim (fun hl => h1.elim (fun h => .inl (Nat.le_trans hl h)) .inr) .inr)) (cmp.sound h)

/-- **The memory**, with the number of rows that may still be added to it. Moments with fewer than `least` hidden unknowns are neither remembered nor looked up: with
one of them, trying it is less work. -/
structure Memory where
  entries : List Entry := []
  least : Nat := 2
  room : Nat := 100000

/-- One more entry, if there is room for its rows. -/
def Memory.add (m : Memory) (e : Entry) : Memory :=
  if m.least ≤ e.hidden.length ∧ e.rows.length ≤ m.room then { m with entries := e :: m.entries, room := m.room - e.rows.length } else m

/-- The first entry about this moment. -/
def Memory.look (cmp : Compare) (m : Memory) (limit : Nat) (names hidden : List Nat) (rows : List Row) (mark : Nat) :
    Option { e : Entry // e.fits cmp limit names hidden rows mark = true } :=
  go m.entries
where
  go : List Entry → Option { e : Entry // e.fits cmp limit names hidden rows mark = true }
    | [] => none
    | e :: es => if h : e.fits cmp limit names hidden rows mark = true then some ⟨e, h⟩ else go es

/-! ## The search -/

/-- **The reply for one moment of the search, with its proof.** -/
inductive Reply (limit : Nat) (names hidden : List Nat) (rows : List Row) where
  | order (xs : List Nat) (ok : xs.Perm hidden ∧ ∀ after, ∃ r, go limit names xs after rows = .ok r)
  | dead (wide : Bool) (hopeless : Hopeless limit wide names hidden rows)
  /-- The links were used up. **This can't become an entry.** -/
  | links

/-- The reply for what is left when `c` has gone. -/
abbrev After (limit : Nat) (names hidden : List Nat) (c : Cand) : Type := Reply limit (names.erase c.name) (hidden.erase c.name) c.parts.project

/-- That nothing works after `c`. -/
abbrev Gone (limit : Nat) (wide : Bool) (names hidden : List Nat) (c : Cand) : Prop :=
  Hopeless limit wide (names.erase c.name) (hidden.erase c.name) c.parts.project

theorem Hopeless.or {limit : Nat} {a : Bool} (b : Bool) {names hidden : List Nat} {rows : List Row} (h : Hopeless limit a names hidden rows) :
    Hopeless limit (a || b) names hidden rows := fun l hl => h l (hl.imp id fun h => (Bool.or_eq_false_iff.mp h).1)

/-- **If nothing works after any that can go, nothing works.** -/
theorem hopeless_node {limit : Nat} {wide : Bool} {names hidden : List Nat} {rows : List Row} (hw : wide = false → (look limit names rows hidden).wide = 0)
    (h : ∀ c ∈ (look limit names rows hidden).cands, Gone limit wide names hidden c) (h0 : hidden ≠ []) : Hopeless limit wide names hidden rows := by
  intro limit' hl order after ho hr
  cases order with
  | nil => exact h0 (List.eq_nil_of_length_eq_zero ho.length_eq.symm)
  | cons x order =>
    obtain ⟨-, p, hp, hr, h1⟩ := go_cons.mp hr
    have hx : x ∈ hidden := ho.mem_iff.mp (.head _)
    rcases look_all (limit := limit) x hx p hp with ⟨-, hc⟩ | ⟨h3, h4⟩
    · exact h _ hc limit' hl order (after + 1) (ho.trans (perm_erase hx)).cons_inv h1
    · exact hl.elim (by omega) fun e => h4 (hw e)

section Search

variable {limit : Nat} {names hidden : List Nat} {rows : List Row}

/-- The state after a reply: the links that are left, and the memory. -/
abbrev Next (α : Type) : Type := α × Nat × Memory

/-- The candidates `cs` one after another, where those among `all` that aren't in `cs` have failed. -/
def tries (all : List Cand) (f : (c : Cand) → c ∈ all → Nat → Memory → Next (After limit names hidden c))
    (win : ∀ c ∈ all, ∀ xs, (xs.Perm (hidden.erase c.name) ∧ ∀ after, ∃ r, go limit (names.erase c.name) xs after c.parts.project = .ok r) →
      (c.name :: xs).Perm hidden ∧ ∀ after, ∃ r, go limit names (c.name :: xs) after rows = .ok r)
    (base : Bool) (lose : ∀ wide, (wide = false → base = false) → (∀ c ∈ all, Gone limit wide names hidden c) → Hopeless limit wide names hidden rows) :
    (cs : List Cand) → (∀ c ∈ cs, c ∈ all) → (wide : Bool) → (wide = false → base = false) → (∀ c ∈ all, c ∈ cs ∨ Gone limit wide names hidden c) →
    Nat → Memory → Next (Reply limit names hidden rows)
  | [], _, wide, hw, gone, left, m => (.dead wide (lose wide hw fun c hc => (gone c hc).resolve_left nofun), left, m)
  | _ :: _, _, _, _, _, 0, m => (.links, 0, m)
  | c :: cs, sub, wide, hw, gone, left + 1, m => match f c (sub c (.head _)) left m with
    | (.order xs ok, l, m) => (.order (c.name :: xs) (win c (sub c (.head _)) xs ok), l, m)
    | (.links, l, m) => (.links, l, m)
    | (.dead w h, l, m) => tries all f win base lose cs (fun d hd => sub d (.tail _ hd)) (w || wide) (fun e => hw (Bool.or_eq_false_iff.mp e).2)
        (fun d hd => (gone d hd).elim (fun hd => (List.mem_cons.mp hd).elim (fun e => .inr (by rw [e]; exact h.or wide)) .inl)
          fun hd => .inr (by rw [Bool.or_comm]; exact hd.or w)) l m

end Search

/-- **The full search with a memory**, for `k` hidden unknowns. What fails is remembered, whole parts of the search only. -/
def search (cmp : Compare) (pol : Policy) (limit : Nat) : (k : Nat) → (names hidden : List Nat) → (rows : List Row) → hidden.length = k → Places names hidden →
    Nat → Memory → Next (Reply limit names hidden rows)
  | 0, _, _, _, hk, _, left, m => (.order [] (by cases List.eq_nil_of_length_eq_zero hk; exact ⟨.nil, fun _ => ⟨_, rfl⟩⟩), left, m)
  | k + 1, names, hidden, rows, hk, hp, left, m =>
    let mark := if m.least ≤ k + 1 then cmp.mark rows else 0
    match if m.least ≤ k + 1 then m.look cmp limit names hidden rows mark else none with
    | some e => (.dead e.1.wide (e.1.sound e.2), left, m)
    | none =>
      let l := look limit names rows hidden
      let base := l.wide != 0
      let out := tries l.cands (fun c hc => search cmp pol limit k (names.erase c.name) (hidden.erase c.name) c.parts.project
          (erase_length (look_ready c hc).1 hk) (hp.erase (look_ready c hc).1))
        (fun c hc xs ok => by
          obtain ⟨hx, h1, h2⟩ := look_ready c hc
          exact ⟨(ok.1.cons _).trans (perm_erase hx).symm, fun after => go_cons.mpr ⟨hp.there _ hx, c.parts, h1, h2, ok.2 _⟩⟩)
        base (fun wide hw h => hopeless_node (fun e => by have := hw e; exact Decidable.not_not.mp fun h => by rw [show base = true from bne_iff_ne.mpr h] at this; cases this) h
          (fun e => by rw [e] at hk; cases hk))
        (pol.sort l.cands) (fun c hc => (pol.same _ _).mp hc) base id (fun c hc => .inl ((pol.same _ _).mpr hc)) left m
      match out with
      | (.dead wide h, left, m) => (.dead wide h, left, m.add ⟨limit, wide, names, hidden, rows, h, mark⟩)
      | (.order xs ok, left, m) => (.order xs ok, left, m)
      | (.links, left, m) => (.links, left, m)

/-! ## The same answer as without a memory -/

/-- Step M43's reply `f`, with `l` links left, and the reply here, with `l'` left. Where step M43 used its links up, nothing is said. -/
def Agrees {limit : Nat} {names hidden : List Nat} {rows : List Row} (f : Found) (l : Nat) (r : Reply limit names hidden rows) (l' : Nat) : Prop :=
  match f, r with
  | .order xs, .order ys _ => xs = ys ∧ l ≤ l'
  | .dead .., .dead .. => l ≤ l'
  | .links, _ => True
  | _, _ => False

theorem plain_tries_left {f : Cand → Nat → Found × Nat} (hf : ∀ c left, (f c left).2 ≤ left) : ∀ (cs : List Cand) (u w left : Nat),
    (M43Order.tries f u w cs left).2 ≤ left
  | [], _, _, _ => Nat.le_refl _
  | _ :: _, _, _, 0 => Nat.le_refl _
  | c :: cs, u, w, left + 1 => by
    have := hf c left
    rw [M43Order.tries]
    split
    · rename_i h; rw [h] at this; exact Nat.le_succ_of_le this
    · rename_i h; rw [h] at this; exact Nat.le_succ_of_le this
    · rename_i h; rw [h] at this; exact Nat.le_succ_of_le (Nat.le_trans (plain_tries_left hf cs _ _ _) this)

/-- Step M43's search doesn't gain links. -/
theorem plain_left {pol : Policy} {t : Reach} {limit : Nat} : ∀ (k : Nat) (names hidden : List Nat) (rows : List Row) (left : Nat),
    (M43Order.search pol t limit k names hidden rows left).2 ≤ left
  | 0, _, _, _, _ => Nat.le_refl _
  | k + 1, _, _, _, _ => plain_tries_left (fun _ _ => plain_left k _ _ _ _) _ _ _ _

theorem tries_same {limit : Nat} {names hidden : List Nat} {rows : List Row} {all : List Cand}
    {f : (c : Cand) → c ∈ all → Nat → Memory → Next (After limit names hidden c)} {g : Cand → Nat → Found × Nat}
    (hf : ∀ c hc left left' m, left ≤ left' → Agrees (g c left).1 (g c left).2 (f c hc left' m).1 (f c hc left' m).2.1) {win base lose} :
    ∀ {cs : List Cand} {sub wide hw gone} {u w left left' : Nat} {m : Memory}, left ≤ left' →
      Agrees (M43Order.tries g u w cs left).1 (M43Order.tries g u w cs left).2 (tries (rows := rows) all f win base lose cs sub wide hw gone left' m).1
        (tries (rows := rows) all f win base lose cs sub wide hw gone left' m).2.1
  | [], _, _, _, _, _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, _, 0, _, _, _ => trivial
  | _ :: _, _, _, _, _, _, _, _ + 1, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | c :: cs, sub, _, _, _, u, w, left + 1, left' + 1, m, h => by
    have := hf c (sub c (.head _)) left left' m (Nat.le_of_succ_le_succ h)
    rw [M43Order.tries, tries]
    cases hg : g c left with
    | mk p l =>
      rw [hg] at this
      cases hq : f c (sub c (.head _)) left' m with
      | mk q r =>
        obtain ⟨l', m'⟩ := r
        rw [hq] at this
        cases p with
        | links => trivial
        | order xs => cases q with
          | order ys ok => exact ⟨congrArg (c.name :: ·) this.1, this.2⟩
          | dead | links => exact this.elim
        | dead u' w' => cases q with
          | dead wide hd => exact tries_same hf this
          | order | links => exact this.elim

theorem tries_eq {limit : Nat} {names hidden : List Nat} {rows : List Row} {all : List Cand}
    {f : (c : Cand) → c ∈ all → Nat → Memory → Next (After limit names hidden c)} {g : Cand → Nat → Found × Nat}
    (hf : ∀ c hc left left' m, left ≤ left' → Agrees (g c left).1 (g c left).2 (f c hc left' m).1 (f c hc left' m).2.1) {win base lose}
    {cs : List Cand} {sub wide hw gone} {u w left left' : Nat} {m : Memory} (h : left ≤ left') {r : Reply limit names hidden rows} {l' : Nat} {m' : Memory}
    (e : tries all f win base lose cs sub wide hw gone left' m = (r, l', m')) :
    Agrees (M43Order.tries g u w cs left).1 (M43Order.tries g u w cs left).2 r l' := by
  have := tries_same (rows := rows) hf (win := win) (base := base) (lose := lose) (cs := cs) (sub := sub) (wide := wide) (hw := hw) (gone := gone) (u := u) (w := w)
    (m := m) h
  rwa [e] at this

/-- **Where step M43's full search comes to an answer, this one comes to the same**: the same order, or none. It has at least as many links left. The memory `m` may
hold anything. -/
theorem search_same {cmp : Compare} {pol : Policy} {limit : Nat} : ∀ {k : Nat} {names hidden : List Nat} {rows : List Row} {hk : hidden.length = k}
    {hp : Places names hidden} {left left' : Nat} {m : Memory}, left ≤ left' →
    Agrees (M43Order.search pol .all limit k names hidden rows left).1 (M43Order.search pol .all limit k names hidden rows left).2
      (search cmp pol limit k names hidden rows hk hp left' m).1 (search cmp pol limit k names hidden rows hk hp left' m).2.1
  | 0, _, _, _, _, _, _, _, _, h => ⟨rfl, h⟩
  | k + 1, names, hidden, rows, hk, hp, left, left', m, h => by
    rw [search]
    dsimp only
    split
    · rename_i e _
      have hl := plain_left (pol := pol) (t := .all) (limit := limit) (k + 1) names hidden rows left
      cases hs : M43Order.search pol .all limit (k + 1) names hidden rows left with
      | mk p l =>
        rw [hs] at hl
        cases p with
        | links => trivial
        | dead => exact Nat.le_trans hl h
        | order xs =>
          obtain ⟨h1, h2⟩ := search_order hk hp hs
          exact absurd (h2 0) (e.1.sound e.2 limit (.inl (Nat.le_refl _)) xs 0 h1)
    · rw [M43Order.search]
      split
      all_goals
        rename_i he
        exact tries_eq (fun c hc _ _ m h => search_same (hk := erase_length (look_ready c hc).1 hk) (hp := hp.erase (look_ready c hc).1) (m := m) h) h he

/-! ## The answer -/

/-- **An order with step M35's result for it**, or why there is none, as in step M43. -/
inductive Answer (limit n : Nat) (hidden : List Nat) (rows : List Row) where
  | chain (order : List Nat) (perm : order.Perm hidden) (r : Result rows) (ok : run limit n order rows = .ok r)
  /-- Step M35 refuses every order. With `wide = false` it does so with any limit. -/
  | exhausted (wide : Bool) (none : ∀ limit', limit' ≤ limit ∨ wide = false → ∀ order : List Nat, order.Perm hidden → ¬ ∃ r, run limit' n order rows = .ok r)
  | links
  /-- A hidden unknown isn't one of the `n`, or is named twice. -/
  | places

/-- **The unknowns `hidden` out of the rows of `n` unknowns**, with at most `links` links tried. The number is how many were. The memory `m` may come from
another search, about other rows or with another limit. -/
def find (cmp : Compare) (pol : Policy) (limit links n : Nat) (hidden : List Nat) (rows : List Row) (m : Memory := {}) : Next (Answer limit n hidden rows) :=
  if hp : hidden.Nodup ∧ ∀ x ∈ hidden, x < n then
    match search cmp pol limit hidden.length (List.range n) hidden rows rfl ⟨hp.1, fun x hx => List.mem_range.mpr (hp.2 x hx)⟩ links m with
    | (.order xs ok, l, m) =>
      let r := resultOf (run limit n xs rows) (ok.2 0)
      (.chain xs ok.1 r.1 r.2, links - l, m)
    | (.dead wide h, l, m) => (.exhausted wide fun l hl order ho => h l hl order 0 ho, links - l, m)
    | (.links, l, m) => (.links, links - l, m)
  else (.places, 0, m)

/-- Step M43's answer `a` after `l` links, and the one here after `l'`. -/
def Same {limit n : Nat} {hidden : List Nat} {rows : List Row} (a : M43Order.Answer limit n hidden rows) (l : Nat) (b : Answer limit n hidden rows) (l' : Nat) :
    Prop :=
  match a, b with
  | .chain xs .., .chain ys .. => xs = ys ∧ l' ≤ l
  | .exhausted .., .exhausted .. => l' ≤ l
  | .links, _ => True
  | .places, .places => True
  | _, _ => False

/-- **The answer is step M43's**, wherever that search comes to one, whatever is in the memory. It takes no more links. -/
theorem find_same {cmp : Compare} {pol : Policy} {limit links n : Nat} {hidden : List Nat} {rows : List Row} {m : Memory} {a : M43Order.Answer limit n hidden rows}
    {l : Nat} (h : M43Order.find pol .all limit links n hidden rows = (a, l)) :
    Same a l (find cmp pol limit links n hidden rows m).1 (find cmp pol limit links n hidden rows m).2.1 := by
  cases h' : find cmp pol limit links n hidden rows m with
  | mk b r =>
    obtain ⟨l', m'⟩ := r
    unfold M43Order.find at h
    unfold find at h'
    by_cases hp : hidden.Nodup ∧ ∀ x ∈ hidden, x < n
    · rw [dite_eq_left hp] at h h'
      have key := search_same (cmp := cmp) (pol := pol) (limit := limit) (k := hidden.length) (names := List.range n) (hidden := hidden) (rows := rows)
        (hk := rfl) (hp := ⟨hp.1, fun x hx => List.mem_range.mpr (hp.2 x hx)⟩) (m := m) (Nat.le_refl links)
      split at h
      all_goals
        rename_i hs
        rw [hs] at key
        split at h'
        all_goals
          rename_i hs'
          rw [hs'] at key
          cases h; cases h'
          first
            | exact trivial
            | exact key.elim
            | exact ⟨key.1, Nat.sub_le_sub_left key.2 _⟩
            | exact Nat.sub_le_sub_left key _
    · rw [dite_eq_right hp] at h h'
      cases h; cases h'; trivial

end Cleap.Bridge.M59Memo
