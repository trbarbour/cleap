import Cleap.Bridge.M83Sums

/-!
# Cleap.Bridge.M93Store: a store of sums that is asked by the rows themselves (step M93, an experiment)

doc/TASK-LEAN-AFTER-811.md M93; doc/reports/REPORT-M93.md. The two halves of step M83's search make many sums twice, and refuse some of them twice. A name such as
"line 3" means another row in the other half, so a sum is asked for by its actual rows and multipliers, in their order.

* `Term`, `Key`: a row with its multiplier. `0 ≤ y` for an unknown is named by the unknown, because that row is the same everywhere.
* `Entry`: what is known of a key: how many bits its sum needs, and the sum. **Each entry carries the proof that it is right**, so no store can give a wrong answer.
* `Entry.bits` and not a verdict: whether a limit refuses the sum follows from it, for each limit.
* `Store`: buckets by a hash. `find?` compares the whole key, so equal hashes do no harm.
* `keyOf`, `keyOf_total`, `keyOf_loads`: the key says all that a sum and its estimate depend on.
-/

namespace Cleap.Bridge.M93Store

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M66Width (Loads loads moreAll)
open Cleap.Bridge.M66Find (needSum)

/-! ## Keys -/

/-- A row of a sum, by what it says. -/
inductive Term where
  /-- `0 ≤ y`, for this unknown. -/
  | unknown (j : Nat)
  | row (r : Row)
  deriving DecidableEq, Repr

def Term.says (n : Nat) : Term → Row
  | .unknown j => (AbsCases.unit n j (-1), 0)
  | .row r => r

/-- The rows of a sum with their multipliers, in their order. The names that a half gives to its lines aren't in it. -/
abbrev Key := List (Int × Term)

/-- The sum, from the key alone. -/
def Key.sum (n : Nat) : Key → Row
  | [] => (List.replicate n 0, 0)
  | (m, t) :: k => plus m (t.says n) (Key.sum n k)

def Key.loads (n : Nat) : Key → Loads
  | [] => ⟨List.replicate n {}, {}⟩
  | (m, t) :: k => let l := Key.loads n k; ⟨moreAll m (t.says n).1 l.coefficients, l.constant.more m (t.says n).2⟩

/-- What a source says, if it is there. -/
def termOf (n : Nat) (gs : List Con) (ls : List Line) : Src → Option Term
  | .unknown j => if j < n then some (.unknown j) else none
  | s => match M23Round.find n gs ls ls.length s with
    | .ok r => some (.row r)
    | .error _ => none

/-- The key of a sum. There is none where step M23 makes no sum: for a negative multiplier or a missing source. -/
def keyOf (n : Nat) (gs : List Con) (ls : List Line) : List (Int × Src) → Option Key
  | [] => some []
  | (m, s) :: ps =>
    if m < 0 then none else match termOf n gs ls s, keyOf n gs ls ps with
      | some t, some k => some ((m, t) :: k)
      | _, _ => none

variable {n : Nat} {gs : List Con} {ls : List Line}

theorem termOf_says {s : Src} {t : Term} (h : termOf n gs ls s = some t) : M23Round.find n gs ls ls.length s = .ok (t.says n) := by
  have row : ∀ {x : Except Why Row}, (match x with | .ok r => some (Term.row r) | .error _ => none) = some t → x = .ok (t.says n) := by
    intro x h
    cases x with
    | ok r => cases h; rfl
    | error => cases h
  cases s with
  | unknown j =>
    unfold termOf at h
    dsimp only at h
    split at h
    · rename_i hj; cases h; exact ite_eq_left hj
    · cases h
  | row i => exact row h
  | line i => exact row h

/-- **The key says all that the sum and its estimate depend on.** -/
theorem keyOf_says : ∀ {ps : List (Int × Src)} {k : Key}, keyOf n gs ls ps = some k →
    total n (M23Round.find n gs ls ls.length) ps = .ok (k.sum n) ∧ loads n (M23Round.find n gs ls ls.length) ps = .ok (k.loads n)
  | [], _, h => by cases h; exact ⟨rfl, rfl⟩
  | (m, s) :: ps, k, h => by
    unfold keyOf at h
    split at h
    · cases h
    · rename_i hm
      split at h
      · rename_i t k' ht hk
        cases h
        obtain ⟨h1, h2⟩ := keyOf_says hk
        have h3 := termOf_says ht
        unfold total loads
        rw [ite_eq_right hm, ite_eq_right hm, h1, h2, h3]
        exact ⟨rfl, rfl⟩
      · cases h

/-! ## Entries -/

/-- What is known of a sum. **The two proofs make a wrong entry impossible**, whoever made it. -/
structure Entry (n : Nat) where
  key : Key
  /-- What the sum needs, as step M66 estimates it. A limit refuses the sum exactly if it is smaller. -/
  bits : Option Nat
  row : Option Row
  bits_ok : ∀ b, bits = some b → b = (key.loads n).bits
  row_ok : ∀ r, row = some r → r = key.sum n

/-- The bits, from the entry or worked out. -/
def Entry.need (e : Entry n) : { b : Nat // b = (e.key.loads n).bits } := match h : e.bits with
  | some b => ⟨b, e.bits_ok b h⟩
  | none => ⟨_, rfl⟩

def Entry.says (e : Entry n) : { r : Row // r = e.key.sum n } := match h : e.row with
  | some r => ⟨r, e.row_ok r h⟩
  | none => ⟨_, rfl⟩

def Entry.empty (n : Nat) (k : Key) : Entry n := ⟨k, none, none, nofun, nofun⟩

def Entry.withBits (e : Entry n) (b : { b : Nat // b = (e.key.loads n).bits }) : Entry n := { e with bits := some b.1, bits_ok := fun _ h => by cases h; exact b.2 }

def Entry.withRow (e : Entry n) (r : { r : Row // r = e.key.sum n }) : Entry n := { e with row := some r.1, row_ok := fun _ h => by cases h; exact r.2 }

/-! ## The store -/

/-- Only the lowest 64 bits count. The kernel can work it out. -/
def mix (h : UInt64) (z : Int) : UInt64 := (h * (1099511628211 : UInt64) + UInt64.ofNat z.natAbs) ^^^ (h >>> (29 : UInt64))

def Term.hash (h : UInt64) : Term → UInt64
  | .unknown j => mix (h + 1) j
  | .row r => mix (r.1.foldl mix h) r.2

def Key.hash (k : Key) : UInt64 := k.foldl (fun h (m, t) => t.hash (mix h m)) 14695981039346656037

/-- Buckets of entries, the newest first. -/
structure Store (n : Nat) where
  buckets : Array (List (Entry n))

def Store.empty (n : Nat) (size : Nat) : Store n := ⟨.replicate size []⟩

def Store.place (s : Store n) (k : Key) : Nat := (k.hash.toNat) % s.buckets.size

/-- **Only an entry with exactly this key.** -/
def Store.find? (s : Store n) (k : Key) (i : Nat) : Option { e : Entry n // e.key = k } := pick (s.buckets.getD i [])
where
  pick : List (Entry n) → Option { e : Entry n // e.key = k }
    | [] => none
    | e :: es => if h : e.key = k then some ⟨e, h⟩ else pick es

def Store.put (s : Store n) (i : Nat) (e : Entry n) : Store n := ⟨s.buckets.modify i (e :: ·)⟩

end Cleap.Bridge.M93Store
