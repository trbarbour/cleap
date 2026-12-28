{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31T, the part that runs: one index of a plan's splits, for both readers. It has the plan's own
-- shape, one side for each side that the first decisions leave open. At each block it keeps CA30I's index
-- of names, and where the block's bits come from in a requested row. A lazy program makes a part when a
-- reader first comes there, and later chunks find it made. The type says for which request, first decisions
-- and plan it is, so an index of other decisions can't be used. No proof is here.
module CA31T.Index where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; sameID ; decided)
open import CA11C.Compressed using (Trie ; at ; put)
open import CA14C.Program using (Keys ; Bits ; Var ; look ; satisfies)
open import CA15A.Translate using (aged)
open import CA19B.Plan using (Plan ; block ; split ; Route)
open import CA20C.Assign using (or-false)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; step)
open import CA30I.Known using (Kept ; trie ; start ; extend ; retyped)
open import CA30I.Reader using (Ready ; ready)
open import CA31I.Place using (Found ; cells)

private variable
  A : Set
  δ ε : Decisions

------------------------------------------------------------------------
-- 1. Where the value of a name comes from: a place of the row, or something that is the same for all rows

data Source (m : Nat) : Set where
  place-of : Var m → Source m
  always   : Bool → Source m

value-of : (m : Nat) → Source m → Bits m → Bool
value-of m (place-of x) ρ = look m ρ x
value-of m (always b)   ρ = b

one-later : {m : Nat} → Source m → Source (suc m)
one-later (place-of x) = place-of (inr x)
one-later (always b)   = always b

if-here : {m : Nat} → Bool → Source m → Source (suc m)
if-here true  s = place-of (inl tt)
if-here false s = one-later s

source : (m : Nat) → Keys m → Decisions → ID → Source m
source zero    _        δ i = always (or-false (decided i δ))
source (suc m) (j , js) δ i = if-here (sameID i j) (source m js δ i)

------------------------------------------------------------------------
-- 2. The draws of a block. Each one was decided before the block, or is drawn here for the first time, or again.

data Ask (m : Nat) : Set where
  told  : Bool → Ask m
  again : Source m → Ask m
  first : Source m → Ask m

Script : Nat → Nat → Set
Script m zero    = ⊤
Script m (suc n) = Ask m × Script m n

-- `just nothing` is a name that was drawn in this block.
Seen : Set
Seen = Trie (Maybe Bool)

module _ (m : Nat) (ws : Keys m) (δ₀ : Decisions) where

  script  : (n : Nat) → Seen → Keys n → Script m n
  scriptC : Maybe (Maybe Bool) → (n : Nat) → Seen → ID → Keys n → Script m (suc n)
  script zero    T _        = tt
  script (suc n) T (i , is) = scriptC (at T i) n T i is
  scriptC (just (just b)) n T i is = told b , script n T is
  scriptC (just nothing)  n T i is = again (source m ws δ₀ i) , script n T is
  scriptC nothing         n T i is = first (source m ws δ₀ i) , script n (put i nothing T) is

  ------------------------------------------------------------------------
  -- 3. The index. `ε` are the decisions at this point of the plan.

  data Splits {A : Set} : Decisions → Plan A → Set where
    at-block : {n : Nat} {ks : Keys n} {gs : _} {g : Bits n → A} → Kept ε → Script m n → Splits ε (block n ks gs g)
    only     : {i : ID} {p q : Plan A} → Splits ε p → Splits ε (split i p q)
    other    : {i : ID} {p q : Plan A} → Splits ε q → Splits ε (split i p q)
    either   : {i : ID} {p q : Plan A} → Source m → Splits ((i , false) ∷ ε) p → Splits ((i , true) ∷ ε) q → Splits ε (split i p q)

  splits  : Kept ε → (p : Plan A) → Splits ε p
  splitsC : Maybe Bool → Kept ε → (i : ID) (p q : Plan A) → Splits ε (split i p q)
  splits K (block n ks gs g) = at-block K (script n (retyped just (trie K)) ks)
  splits K (split i p q)     = splitsC (at (trie K) i) K i p q
  splitsC (just false) K i p q = only (splits K p)
  splitsC (just true)  K i p q = other (splits K q)
  splitsC nothing      K i p q = either (source m ws δ₀ i) (splits (extend K i false) p) (splits (extend K i true) q)

  -- The index of this request, with the evidence that it is that one
  record Index {A : Set} (p : Plan A) : Set where
    constructor index
    field
      shared : Splits δ₀ p
      right  : shared ≡ splits (start δ₀) p

  made : (p : Plan A) → Index p
  made p = index (splits (start δ₀) p) refl

  ------------------------------------------------------------------------
  -- 4. What CA30H's reader asks: the end of a row's own path

  if-won : Bool → A → Kind A
  if-won true  v = won v
  if-won false v = lost

  drawn-on : (n : Nat) → Script m n → Keys n → Nat → Bits m → (Bits n → End A) → End A
  drawn-on zero    _                 _        f       ρ k = k tt
  drawn-on (suc n) (told b , s)  (i , is) f       ρ k = drawn-on n s is f ρ λ β → k (b , β)
  drawn-on (suc n) (again x , s) (i , is) f       ρ k = drawn-on n s is f ρ λ β → k (value-of m x ρ , β)
  drawn-on (suc n) (first x , s) (i , is) zero    ρ k = [] , halted
  drawn-on (suc n) (first x , s) (i , is) (suc f) ρ k = step i (value-of m x ρ) (drawn-on n s is f ρ λ β → k (value-of m x ρ , β))

  followed  : {p : Plan A} → Splits ε p → Nat → Bits m → End A
  followedC : {i : ID} {p q : Plan A} → Bool → Splits ((i , false) ∷ ε) p → Splits ((i , true) ∷ ε) q → Nat → Bits m → End A
  followed (at-block {n = n} {ks} {gs} {g} K s) f       ρ = drawn-on n s ks f ρ λ β → [] , if-won (satisfies n gs β) (g β)
  followed (only d)                         f       ρ = followed d f ρ
  followed (other d)                        f       ρ = followed d f ρ
  followed (either x d e)                   zero    ρ = [] , halted
  followed (either x d e)                   (suc f) ρ = followedC (value-of m x ρ) d e f ρ
  followedC {i = i} false d e f ρ = step i false (followed d f ρ)
  followedC {i = i} true  d e f ρ = step i true (followed e f ρ)

  ------------------------------------------------------------------------
  -- 5. What CA31I's reader asks: the blocks in order, and the block behind some choices

  walked : {p : Plan A} → Nat → Splits ε p → List (Ready A) → List (Ready A)
  walked t (at-block {n = n} {ks} {gs} {g} K _) rs = ready t K n ks gs g ∷ rs
  walked t (only d)                         rs = walked t d rs
  walked t (other d)                        rs = walked t d rs
  walked t (either _ d e)                   rs = walked (suc t) d (walked (suc t) e rs)

  downwards  : {p : Plan A} → Nat → Splits ε p → Route → List (Ready A) → Found A
  downwardsC : {i : ID} {p q : Plan A} → Bool → Bool → Nat → Splits ((i , false) ∷ ε) p → Splits ((i , true) ∷ ε) q → Route → List (Ready A) → Found A
  downwards t (at-block {n = n} {ks} {gs} {g} K _) []      rs = just (ready t K n ks gs g , rs)
  downwards t (at-block K _)                   (_ ∷ _) rs = nothing
  downwards t (only d)                         π       rs = downwards t d π rs
  downwards t (other d)                        π       rs = downwards t d π rs
  downwards t (either _ d e)                   []      rs = nothing
  downwards t (either {i = i} _ d e)               ((j , b) ∷ π) rs = downwardsC (sameID i j) b t d e π rs
  downwardsC false b     t d e π rs = nothing
  downwardsC true  false t d e π rs = downwards (suc t) d π (walked (suc t) e rs)
  downwardsC true  true  t d e π rs = downwards (suc t) e π rs

  ------------------------------------------------------------------------
  -- 6. From one reader to the other: the choices and the drawn bits of a row, for CA31I's place

  bits-of : (n : Nat) → Script m n → Bits m → Bits n
  bits-of zero    _             ρ = tt
  bits-of (suc n) (told b , s)  ρ = b , bits-of n s ρ
  bits-of (suc n) (again x , s) ρ = value-of m x ρ , bits-of n s ρ
  bits-of (suc n) (first x , s) ρ = value-of m x ρ , bits-of n s ρ

  chosen  : {p : Plan A} → Splits ε p → Bits m → Route
  chosenC : {i : ID} {p q : Plan A} → Bool → Splits ((i , false) ∷ ε) p → Splits ((i , true) ∷ ε) q → Bits m → Route
  chosen (at-block K _) ρ = []
  chosen (only d)       ρ = chosen d ρ
  chosen (other d)      ρ = chosen d ρ
  chosen (either x d e) ρ = chosenC (value-of m x ρ) d e ρ
  chosenC {i = i} false d e ρ = (i , false) ∷ chosen d ρ
  chosenC {i = i} true  d e ρ = (i , true) ∷ chosen e ρ

  cells-at  : {p : Plan A} → Splits ε p → Bits m → List Bool
  cells-atC : {i : ID} {p q : Plan A} → Bool → Splits ((i , false) ∷ ε) p → Splits ((i , true) ∷ ε) q → Bits m → List Bool
  cells-at (at-block {n = n} _ s) ρ = cells n (aged n (bits-of n s ρ))
  cells-at (only d)               ρ = cells-at d ρ
  cells-at (other d)              ρ = cells-at d ρ
  cells-at (either x d e)         ρ = cells-atC (value-of m x ρ) d e ρ
  cells-atC false d e ρ = cells-at d ρ
  cells-atC true  d e ρ = cells-at e ρ
