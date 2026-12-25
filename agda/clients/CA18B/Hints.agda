{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B, what runs: the hints of a guard, and the tree that carries them. The sum is
-- read from left to right, as the generated subtraction does it. Before a variable is
-- read, the bits that it and every later variable still need are announced.
module CA18B.Hints where

open import Kics.Base
open import Kics.Runtime using (ID; Tree; ret; choice; fail; sameID)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Ty; Var; here; there; nat)
open import CA13H.Language renaming (Var to Unknown)
open import CA15E.Prune
open import CA18B.Numbers
open import CA18B.Syntax

------------------------------------------------------------------------
-- The unknowns of the solver are the keys of a list.

size : List ID → Nat
size []       = zero
size (_ ∷ us) = suc (size us)

key : (us : List ID) → Unknown (size us) → ID
key (i ∷ us) (inl _) = i
key (i ∷ us) (inr x) = key us x

unknown-of : (us : List ID) → ID → Maybe (Unknown (size us))
among : (i : ID) (us : List ID) → Bool → Maybe (Unknown (size us)) → Maybe (Unknown (size (i ∷ us)))
unknown-of []       j = nothing
unknown-of (i ∷ us) j = among i us (sameID i j) (unknown-of us j)
among i us true  _        = just (inl tt)
among i us false nothing  = nothing
among i us false (just x) = just (inr x)

keysᴺ : Natᴸ → List ID
keysᴺ zeroᴸ           = []
keysᴺ (sucᴸ a)        = keysᴺ a
keysᴺ (choiceᴺ i l r) = i ∷ (keysᴺ l ++ keysᴺ r)
keysᴺ failᴺ           = []

-- A key outside the list gives no constraint.
atom : {n : Nat} → Maybe (Unknown n) → Bool → Problem n → Problem n
atom nothing  b cs = cs
atom (just x) b cs = x is b ∷ cs

atoms : (us : List ID) → List (ID × Bool) → Problem (size us)
atoms us []             = []
atoms us ((i , b) ∷ bs) = atom (unknown-of us i) b (atoms us bs)

impossible : (n : Nat) → Problem n
impossible zero    = []
impossible (suc n) = inl tt is true ∷ inl tt is false ∷ []

announce : (us : List ID) → Bits → Problem (size us)
announce us nothing   = impossible (size us)
announce us (just bs) = atoms us bs

------------------------------------------------------------------------
-- A sum, read from left to right

data Item (Γ : Ctx) : Set where
  unit : Item Γ
  at   : Var Γ nat → Item Γ

items : {Γ : Ctx} → Sum Γ → List (Item Γ)
items nil     = []
items (up g)  = unit ∷ items g
items (at x)  = at x ∷ []
items (g ⊕ h) = items g ++ items h

position : {Γ : Ctx} {τ : Ty} → Var Γ τ → Nat
position here      = zero
position (there x) = suc (position x)

equal : Nat → Nat → Bool
equal zero    zero    = true
equal (suc a) (suc b) = equal a b
equal _       _       = false

same : {Γ : Ctx} → Var Γ nat → Var Γ nat → Bool
same x y = equal (position x) (position y)

one-more : Bool → Nat → Nat
one-more true  n = suc n
one-more false n = n

times : Nat → Nat → Nat
times zero    v = zero
times (suc c) v = v + times c v

add-ranges : Range → Range → Range
add-ranges (just (a , b)) (just (c , d)) = just (a + c , b + d)
add-ranges _              _              = nothing

-- `v` times `c` and something in the range can be `r`.
fits : Range → Nat → Nat → Nat → Bool
fits nothing        c r v = false
fits (just (a , b)) c r v = at-most (a + times c v) r && at-most r (b + times c v)

all-of : Bits → Bits → Bits
all-of (just bs) (just cs) = just (bs ++ cs)
all-of _         _         = nothing

-- What is left to pay. `nothing` if too much is paid already. The generated program goes
-- on reading then.
Left : Set
Left = Maybe Nat

less-one : Left → Left
less-one nothing        = nothing
less-one (just zero)    = nothing
less-one (just (suc r)) = just r

module _ {Γ : Ctx} (γ : Envᴸ Γ) where

  -- How often a variable still comes, and what else does
  count : Var Γ nat → List (Item Γ) → Nat
  count x []         = 0
  count x (unit ∷ us) = count x us
  count x (at y ∷ us) = one-more (same x y) (count x us)

  others : Var Γ nat → List (Item Γ) → Range
  others-at : Bool → Var Γ nat → Range → Range
  others x []         = just (0 , 0)
  others x (unit ∷ us) = shift (others x us)
  others x (at y ∷ us) = others-at (same x y) y (others x us)
  others-at true  y p = p
  others-at false y p = add-ranges (range (valueᴸ y γ)) p

  -- The bits that `x` needs if the items make `r`
  bits-for : Nat → List (Item Γ) → Var Γ nat → Bits
  bits-for r us x = needed (fits (others x us) (count x us) r) (valueᴸ x γ)

  -- For every variable of `js`, at the last place where it comes
  collect : Nat → List (Item Γ) → List (Item Γ) → Bits
  collect-at : Nat → Bits → Bits → Bits
  collect r us []          = just []
  collect r us (unit ∷ js) = collect r us js
  collect r us (at x ∷ js) = collect-at (count x js) (bits-for r us x) (collect r us js)
  collect-at zero    bs cs = all-of bs cs
  collect-at (suc _) bs cs = cs

  bits : Left → List (Item Γ) → Bits
  bits nothing  us = nothing
  bits (just r) us = collect r us us

  ----------------------------------------------------------------------
  -- The tree. `is` lists the unknowns' keys, and `T` is what follows a guard that holds.

  module _ {A : Set} (ks : List ID) (T : Tree A) where

    plain : Tree A → Hinted (size ks) A
    plain (ret v)        = ret v
    plain (choice i l r) = choice i (plain l) (plain r)
    plain fail           = fail

    end : Left → Hinted (size ks) A
    end (just zero)    = plain T
    end (just (suc _)) = fail
    end nothing        = fail

    items-tree  : Left → List (Item Γ) → Hinted (size ks) A
    number-tree : Left → Natᴸ → List (Item Γ) → Hinted (size ks) A
    items-tree o []          = end o
    items-tree o (unit ∷ us) = items-tree (less-one o) us
    items-tree o (at x ∷ us) = under (announce ks (bits o (at x ∷ us))) (number-tree o (valueᴸ x γ) us)
    number-tree o zeroᴸ           us = items-tree o us
    number-tree o (sucᴸ a)        us = number-tree (less-one o) a us
    number-tree o (choiceᴺ i l r) us = choice i (number-tree o l us) (number-tree o r us)
    number-tree o failᴺ           us = fail

-- The guard with its hints
hinted : {Γ : Ctx} → Sum Γ → Nat → Envᴸ Γ → Pairᴸ → (ks : List ID) → Hinted (size ks) (Nat × Nat)
hinted g t γ p ks = items-tree γ ks (observePair p) (just t) (items g)
