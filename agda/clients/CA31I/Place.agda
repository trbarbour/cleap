{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31I, the part that runs: two ways to go on with CA30I's indexed reader after a reply. The state
-- can be kept, with its index of names. Or only a PLACE is kept: the choices at the splits that lead
-- to the block, and the bits of the next row. From a place, the fuel and the first decisions the state
-- is made again: one walk down the plan, which extends the index of the first decisions, and one start
-- of the solver. A `Slip` is a place with its fuel and decisions as data, to be compared when it comes back.
module CA31I.Place where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; Status ; sameID ; _≤_)
open import CA11C.Compressed using (at)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store ; Form ; val)
open import CA14C.Contract using (≤-or-more)
open import CA14C.Program using (Guards ; same-bit)
open import CA15A.Solve using (store)
open import CA19B.Plan using (Plan ; block ; split ; Route)
open import CA30I.Known
open import CA30I.Reader

private variable
  A : Set
  δ : Decisions

------------------------------------------------------------------------
-- 1. The choices that lead to a block. A split that was decided before isn't one of them.

-- The decisions after these choices, the first split first
onto : Route → Decisions → Decisions
onto []      δ = δ
onto (d ∷ π) δ = onto π (d ∷ δ)

-- The newest `k` decisions, the oldest of them first
newest-of : Nat → Decisions → Route → Route
newest-of zero    _        π = π
newest-of (suc k) []       π = π
newest-of (suc k) (d ∷ ds) π = newest-of k ds (d ∷ π)

-- A block knows its decisions and how many of them were drawn on the way. So no list of its own is kept.
way : Ready A → Route
way r = newest-of (draws r) (Ready.here r) []

-- Down the plan along these choices: the block there, and the blocks behind it
Found : Set → Set
Found A = Maybe (Ready A × List (Ready A))

down  : Nat → Kept δ → Plan A → Route → List (Ready A) → Found A
downC : Maybe Bool → Nat → Kept δ → ID → Plan A → Plan A → Route → List (Ready A) → Found A
turn  : Bool → Bool → Nat → Kept δ → ID → Plan A → Plan A → Route → List (Ready A) → Found A
down t K (block n ks gs g) []      rs = just (ready t K n ks gs g , rs)
down t K (block n ks gs g) (_ ∷ _) rs = nothing
down t K (split i p q)     π       rs = downC (at (trie K) i) t K i p q π rs
downC (just false) t K i p q π             rs = down t K p π rs
downC (just true)  t K i p q π             rs = down t K q π rs
downC nothing      t K i p q []            rs = nothing
downC nothing      t K i p q ((j , b) ∷ π) rs = turn (sameID i j) b t K i p q π rs
turn false b     t K i p q π rs = nothing
turn true  false t K i p q π rs = down (suc t) (extend K i false) p π (walk (suc t) (extend K i true) q rs)
turn true  true  t K i p q π rs = down (suc t) (extend K i true) q π rs

------------------------------------------------------------------------
-- 2. A row as a list of bits, the last position first

cells : (n : Nat) → Val n → List Bool
cells zero    _       = []
cells (suc n) (ρ , b) = b ∷ cells n ρ

filled : (n : Nat) → List Bool → Maybe (Val n)
with-bit : (n : Nat) → Bool → Maybe (Val n) → Maybe (Val (suc n))
filled zero    []       = just tt
filled zero    (_ ∷ _)  = nothing
filled (suc n) []       = nothing
filled (suc n) (b ∷ bs) = with-bit n b (filled n bs)
with-bit n b nothing  = nothing
with-bit n b (just ρ) = just (ρ , b)

-- Is it a row of this store?
fits : (n : Nat) → Val n → Bool → Maybe (Form n) → Bool
fits n ρ b nothing  = true
fits n ρ b (just f) = same-bit b (val n ρ f)

is-row : (n : Nat) → Store n → Val n → Bool
is-row zero    σ       ρ       = true
is-row (suc n) (σ , d) (ρ , b) = fits n ρ b d && is-row n σ ρ

------------------------------------------------------------------------
-- 3. Places. The request is in the type, so the place of another request doesn't fit.

record Place {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) : Set where
  constructor place
  field
    choices : Route
    row     : List Bool
open Place public

ready-of : {f : Nat} → At {A} f → Ready A
ready-of (at-row r σ ρ rs) = r

save : (f : Nat) (δ : Decisions) (p : Plan A) → At {A} f → Place f δ p
save f δ p (at-row r σ ρ rs) = place (way r) (cells (width r) ρ)

module _ {A : Set} (f : Nat) where

  -- The price is known from the pass that makes the conditions, so it is looked at again.
  standing : List Bool → Found A → Maybe (At {A} f)
  weighing : (bs : List Bool) (r : Ready A) → Guards (width r) × Nat → List (Ready A) → Maybe (At {A} f)
  settling : (bs : List Bool) (r : Ready A) → Guards (width r) → (k : Nat) → Paid {A} f k → List (Ready A) → Maybe (At {A} f)
  refilled : (r : Ready A) → Maybe (Store (width r)) → Maybe (Val (width r)) → List (Ready A) → Maybe (At {A} f)
  if-row   : Bool → At {A} f → Maybe (At {A} f)
  standing bs nothing         = nothing
  standing bs (just (r , rs)) = weighing bs r (told-and-priced (width r) (index r) (keys r)) rs
  weighing bs r gk rs = settling bs r (fst gk) (draws r + snd gk) (≤-or-more (draws r + snd gk) f) rs
  settling bs r cs k (inl _) rs = refilled r (store (width r) (cs ++ guards r)) (filled (width r) bs) rs
  settling bs r cs k (inr _) rs = nothing
  refilled r nothing  _        rs = nothing
  refilled r (just σ) nothing  rs = nothing
  refilled r (just σ) (just ρ) rs = if-row (is-row (width r) σ ρ) (at-row r σ ρ rs)
  if-row true  s = just s
  if-row false s = nothing

-- The state is made again from the request and the place.
back : {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) → Place f δ p → Maybe (At {A} f)
back f δ p x = standing f (row x) (down 0 (start δ) p (choices x) [])

-- The status of the blocks that are still to come. Those that were passed, and their status, are gone.
still : {A : Set} (f : Nat) → At {A} f → Status
still f (at-row r σ ρ rs) = charges f rs

------------------------------------------------------------------------
-- 4. Slips: the same without types

record Slip : Set where
  constructor slip
  field
    for-fuel  : Nat
    for-given : Decisions
    choices   : Route
    row       : List Bool

written-out : {A : Set} (f : Nat) (δ : Decisions) {p : Plan A} → Place f δ p → Slip
written-out f δ (place π bs) = slip f δ π bs

same-nat : Nat → Nat → Bool
same-nat zero    zero    = true
same-nat zero    (suc _) = false
same-nat (suc _) zero    = false
same-nat (suc a) (suc b) = same-nat a b

same-given : Decisions → Decisions → Bool
same-given []            []            = true
same-given []            (_ ∷ _)       = false
same-given (_ ∷ _)       []            = false
same-given ((i , b) ∷ δ) ((j , c) ∷ ε) = same-bit b c && (sameID i j && same-given δ ε)

-- Only for the same fuel and the same decisions. Whether the choices and the row are right, `back` finds out.
if-same : {A : Set} {f : Nat} {δ : Decisions} {p : Plan A} → Bool → Route → List Bool → Maybe (Place f δ p)
if-same true  π bs = just (place π bs)
if-same false π bs = nothing

admit : {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) → Slip → Maybe (Place f δ p)
admit f δ p (slip g ε π bs) = if-same (same-nat g f && same-given ε δ) π bs
