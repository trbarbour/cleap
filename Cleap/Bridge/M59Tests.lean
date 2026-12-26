import Cleap.Bridge.M21Client
import Cleap.Bridge.M59Memo

/-!
# Cleap.Bridge.M59Tests: failures that are remembered (step M59)

doc/TASK-LEAN-AFTER-692.md M59; doc/reports/REPORT-M59.md. The unknown at the place 0 stays. The hidden ones are at 1, 2, 3 and 4. A guard is its coefficients, in the
order of the unknowns, and its constant.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop Reply
open Cleap.Bridge.M35Chain
open Cleap.Bridge.M43Order hiding search find tries Answer
open Cleap.Bridge.M59Memo

namespace Cleap.Bridge.M59Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- An answer without its proofs. -/
inductive Said where
  | order (xs : List Nat)
  | exhausted (wide : Bool)
  | links
  | places
  deriving DecidableEq, Repr

def told {limit n : Nat} {hidden : List Nat} {rs : List Row} : Answer limit n hidden rs → Said
  | .chain xs .. => .order xs
  | .exhausted wide _ => .exhausted wide
  | .links => .links
  | .places => .places

def ofReply {limit : Nat} {names hidden : List Nat} {rs : List Row} : Reply limit names hidden rs → Said
  | .order xs _ => .order xs
  | .dead wide _ => .exhausted wide
  | .links => .links

/-- What the search says, the links that it tried, and the memory after it. -/
def with_ (cmp : Compare) (n : Nat) (hidden : List Nat) (s : Guards) (limit : Nat := 100) (links : Nat := 100) (m : Memory := {}) : Said × Nat × Memory :=
  let (a, l, m) := find cmp inOrder limit links n hidden (rows n s) m
  (told a, l, m)

def said (cmp : Compare) (n : Nat) (hidden : List Nat) (s : Guards) (limit : Nat := 100) (links : Nat := 100) (m : Memory := {}) : Said × Nat :=
  let (a, l, _) := with_ cmp n hidden s limit links m
  (a, l)

/-- Step M43's full search, in the same form. -/
def plain (n : Nat) (hidden : List Nat) (s : Guards) (limit : Nat := 100) (links : Nat := 100) : Said × Nat :=
  match M43Order.find inOrder .all limit links n hidden (rows n s) with
  | (.chain xs .., l) => (.order xs, l)
  | (.exhausted _ w, l) => (.exhausted (w != 0), l)
  | (.links, l) => (.links, l)
  | (.places, l) => (.places, l)

/-! ## The same answers with fewer links -/

/-- `s ≤ 0`, `t ≤ s + q`, `s + r ≤ t + q`, for `t`, `s`, `r`, `q` at 1 to 4. -/
def found : Guards := [([0, 0, 1, 0, 0], 0), ([0, 1, -1, 0, -1], 0), ([0, -1, 1, 1, -1], 0)]

/-- `r ≤ q`, `s + r + q ≤ 0`, `q + 1 ≤ r`. -/
def dead : Guards := [([0, 0, 0, 1, -1], 0), ([0, 0, 1, 1, 1], 0), ([0, 0, 0, -1, 1], 1)]

/-- **An order that is found**: the same one, after 18 links without a memory, 17 with the rows as they come, and 16 with the rows in any order. -/
theorem found_said :
    plain 5 [1, 2, 3, 4] found = (.order [3, 4, 1, 2], 18) ∧ said asIs 5 [1, 2, 3, 4] found = (.order [3, 4, 1, 2], 17) ∧
    said anyOrder 5 [1, 2, 3, 4] found = (.order [3, 4, 1, 2], 16) := by decide +kernel

/-- **No order**: 26, 22 and 20 links. No unknown was refused for its rows, so this holds with every limit. -/
theorem dead_said :
    plain 5 [1, 2, 3, 4] dead = (.exhausted false, 26) ∧ said asIs 5 [1, 2, 3, 4] dead = (.exhausted false, 22) ∧
    said anyOrder 5 [1, 2, 3, 4] dead = (.exhausted false, 20) := by decide +kernel

/-- **All 24 ways to give the four hidden unknowns**, one after another with one memory: each answer is step M43's. -/
def permutations : List (List Nat) := (List.range 256).filterMap fun k =>
  let xs := [k / 64 + 1, k / 16 % 4 + 1, k / 4 % 4 + 1, k % 4 + 1]
  if xs.Nodup then some xs else none

theorem all_orders : permutations.length = 24 ∧ (permutations.foldl (fun (ok, m) hidden =>
      let (a, l, m) := with_ anyOrder 5 hidden found (m := m)
      (ok && decide (a = (plain 5 hidden found).1 ∧ l ≤ (plain 5 hidden found).2), m)) (true, ({} : Memory))).1 = true := by decide +kernel

/-! ## What must be compared -/

/-- What one could compare: the limit, the places of all unknowns and of the hidden ones, and the rows. -/
structure Key where
  limit : Nat
  names : List Nat
  hidden : List Nat
  rows : List Row
  deriving DecidableEq

/-- **A search whose memory trusts `same`**, without any proof. It is wrong for some `same`, and only here for that. -/
def loose (same : Key → Key → Bool) (limit : Nat) : Nat → (names hidden : List Nat) → List Row → List Key → Option (List Nat) × List Key
  | 0, _, _, _, m => (some [], m)
  | k + 1, names, hidden, rows, m =>
    let now : Key := ⟨limit, names, hidden, rows⟩
    if m.any (same · now) then (none, m) else
    let r := (look limit names rows hidden).cands.foldl (init := (none, m)) fun (r, m) c => match r with
      | some xs => (some xs, m)
      | none => let (r, m) := loose same limit k (names.erase c.name) (hidden.erase c.name) c.parts.project m; (r.map (c.name :: ·), m)
    match r with
    | (none, m) => (none, now :: m)
    | r => r

/-- `t ≤ s + 1`, `0 ≤ t + s + r`, `a + s ≤ r`, `t + r ≤ 1`. -/
def collides : Guards := [([0, 1, -1, 0], -1), ([0, -1, -1, -1], 0), ([1, 0, 1, -1], 0), ([0, 1, 0, 1], -1)]

/-- **The rows must be compared.** After `t` and then `r` the unknown `s` can't go, and after `r` and then `t` it can. With only the unknowns as the key the two moments
are the same, and the search says that there is no order. -/
theorem rows_count :
    (loose (fun a b => a.names = b.names) 100 3 [0, 1, 2, 3] [1, 2, 3] (rows 4 collides) []).1 = none ∧
    (loose (fun a b => a = b) 100 3 [0, 1, 2, 3] [1, 2, 3] (rows 4 collides) []).1 = some [3, 1, 2] ∧
    (said anyOrder 4 [1, 2, 3] collides).1 = .order [3, 1, 2] := by decide +kernel

/-- From step M43: 12 rows are left after the unknown at 1. -/
def grows : Guards := [([1, -1, 0], 0), ([0, -1, -1], 1), ([0, -1, 1], 0), ([-1, 1, 0], 0), ([0, 1, 0], -5), ([0, 1, -1], -2)]

/-- **The limit on rows must be compared**, where it was the reason. A failure with the limit 11 says nothing about 12. The careless memory takes it over. -/
theorem limit_counts :
    (loose (fun a b => { a with limit := 0 } = { b with limit := 0 }) 12 1 [0, 1, 2] [1] (rows 3 grows)
      (loose (fun _ _ => false) 11 1 [0, 1, 2] [1] (rows 3 grows) []).2).1 = none ∧
    said anyOrder 3 [1] grows 11 = (.exhausted true, 0) ∧
    (said anyOrder 3 [1] grows 12 (m := (with_ anyOrder 3 [1] grows 11).2.2)).1 = .order [1] ∧
    said anyOrder 3 [1] grows 10 (m := (with_ anyOrder 3 [1] grows 11).2.2) = (.exhausted true, 0) := by decide +kernel

/-- **Where the limit was no reason**, the failure is taken over for a higher one, and nothing is tried again. -/
theorem limit_free : said anyOrder 5 [1, 2, 3, 4] dead 200 (m := (with_ anyOrder 5 [1, 2, 3, 4] dead 100).2.2) = (.exhausted false, 0) := by decide +kernel

/-- **A stop at the limit on links isn't remembered as a failure.** After a search with 5 links the next one with that memory still finds the order. By its type an
entry can't come from a stop. -/
theorem stop_isnt_failure :
    said anyOrder 5 [1, 2, 3, 4] found (links := 5) = (.links, 5) ∧
    (said anyOrder 5 [1, 2, 3, 4] found (m := (with_ anyOrder 5 [1, 2, 3, 4] found (links := 5)).2.2)).1 = .order [3, 4, 1, 2] := by decide +kernel

/-- **A result isn't remembered either**, since it depends on what the unknowns are called. The same rows after the unknown at 1 went, and after the one at 2, need the
orders [2] and [1]. -/
theorem results_have_names :
    (find anyOrder inOrder 100 100 3 [2] [([-1, 0, 1], 0)]).2.2.entries.length = 0 ∧
    ofReply (search anyOrder inOrder 100 1 [0, 2] [2] [([-1, 1], 0)] rfl ⟨by decide, by decide⟩ 9 {}).1 = .order [2] ∧
    ofReply (search anyOrder inOrder 100 1 [0, 1] [1] [([-1, 1], 0)] rfl ⟨by decide, by decide⟩ 9 {}).1 = .order [1] := by decide +kernel

/-! ## The size of the memory -/

/-- **Without room nothing is remembered**, and the answer is step M43's with its links. -/
theorem no_room : said anyOrder 5 [1, 2, 3, 4] dead (m := { room := 0 }) = (.exhausted false, 26) ∧
    (with_ anyOrder 5 [1, 2, 3, 4] dead (m := { room := 0 })).2.2.entries.length = 0 := by decide +kernel

/-! ## Back to all orders -/

/-- **The answer means what step M43's means**: for `dead` step M35 refuses every order with every limit. -/
theorem dead_never (limit : Nat) (order : List Nat) (hp : order.Perm [1, 2, 3, 4]) : ¬ ∃ r, run limit 5 order (rows 5 dead) = .ok r := by
  have h : (with_ anyOrder 5 [1, 2, 3, 4] dead).1 = .exhausted false := by decide +kernel
  unfold with_ at h
  revert h
  cases (find anyOrder inOrder 100 100 5 [1, 2, 3, 4] (rows 5 dead) {}) with
  | mk a r => cases a with
    | exhausted wide none => intro h; cases h; exact none limit (.inr rfl) order hp
    | chain | links | places => intro h; cases h

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M59Memo.go_perm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms go_perm
/--
info: 'Cleap.Bridge.M59Memo.search' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M59Memo.search
/--
info: 'Cleap.Bridge.M59Memo.search_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms search_same
/--
info: 'Cleap.Bridge.M59Memo.find_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms find_same
/--
info: 'Cleap.Bridge.M59Tests.dead_never' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms dead_never

end Cleap.Bridge.M59Tests
