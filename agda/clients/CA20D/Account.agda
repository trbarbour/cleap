{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20D, the ordered account of a bounded search of CA19B's plans. It lists, in the order
-- of the search, what is finished and what stopped. A stopped prefix is one item, however many
-- branches lie under it. It keeps the decisions, the position in the plan and the work that is
-- still unpaid. More fuel goes to that item, and what comes of it takes the item's place.
module CA20D.Account where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word using (need)
open import CA19B.Told using (solved)
open import CA19B.Plan

------------------------------------------------------------------------
-- Paying a price with some fuel: nothing is left to pay, or one unit more than the number says.

left-to-pay : Nat → Nat → Maybe Nat
left-to-pay zero    f       = nothing
left-to-pay (suc n) zero    = just n
left-to-pay (suc n) (suc f) = left-to-pay n f

------------------------------------------------------------------------
-- What stopped

data Work (A : Set) : Set where
  -- a split on an open key, and no unit for it
  unsplit : ID → Plan A → Plan A → Work A
  -- a block of which a part is paid: `part … m` still owes `suc m` units
  part    : (n : Nat) → Keys n → Guards n → (Bits n → A) → Nat → Work A

record Held (A : Set) : Set where
  constructor held
  field
    decisions : Decisions
    position  : Route                                    -- from the root of the plan, first split first
    work      : Work A
open Held public

data Item (A : Set) : Set where
  have : List A → Item A                                 -- a finished block and its answers, maybe none
  wait : Held A → Item A

Account : Set → Set
Account A = List (Item A)

------------------------------------------------------------------------
-- A bounded run

infixl 5 _▹_
_▹_ : Route → (ID × Bool) → Route
π ▹ x = π ++ x ∷ []

settle : {A : Set} → Maybe Nat → Decisions → Route → (n : Nat) → Keys n → Guards n → (Bits n → A) → Account A
settle nothing  δ π n ks gs g = have (map g (solved n δ ks gs)) ∷ []
settle (just m) δ π n ks gs g = wait (held δ π (part n ks gs g m)) ∷ []

account  : {A : Set} → Nat → Decisions → Route → Plan A → Account A
accountC : {A : Set} → Maybe Bool → Nat → Decisions → Route → ID → Plan A → Plan A → Account A
account f δ π (block n ks gs g) = settle (left-to-pay (need n δ ks) f) δ π n ks gs g
account f δ π (split i p q)     = accountC (decided i δ) f δ π i p q
accountC (just false) f       δ π i p q = account f δ (π ▹ (i , false)) p
accountC (just true)  f       δ π i p q = account f δ (π ▹ (i , true)) q
accountC nothing      zero    δ π i p q = wait (held δ π (unsplit i p q)) ∷ []
accountC nothing      (suc f) δ π i p q = account f ((i , false) ∷ δ) (π ▹ (i , false)) p ++ account f ((i , true) ∷ δ) (π ▹ (i , true)) q

------------------------------------------------------------------------
-- More fuel. The root plan isn't needed, a finished item isn't touched, and the units that a
-- block has already got are not asked for again.

resume : {A : Set} → Nat → Held A → Account A
resume g (held δ π (unsplit i p q))   = accountC nothing g δ π i p q
resume g (held δ π (part n ks gs h m)) = settle (left-to-pay (suc m) g) δ π n ks gs h

go-on : {A : Set} → Nat → Item A → Account A
go-on g (have xs) = have xs ∷ []
go-on g (wait h)  = resume g h

resume-all : {A : Set} → Nat → Account A → Account A
resume-all g is = each is (go-on g)

------------------------------------------------------------------------
-- What a caller sees, and what waits

one : {A : Set} → Item A → Outcome A
one (have xs) = outcome xs exhausted
one (wait h)  = outcome [] cut

told-by : {A : Set} → Account A → Outcome A
told-by []       = none
told-by (i ∷ is) = join (one i) (told-by is)

waiting-in : {A : Set} → Item A → List (Held A)
waiting-in (have xs) = []
waiting-in (wait h)  = h ∷ []

waiting : {A : Set} → Account A → List (Held A)
waiting is = each is waiting-in

-- The plan that a stopped prefix is at
plan-of : {A : Set} → Work A → Plan A
plan-of (unsplit i p q)     = split i p q
plan-of (part n ks gs g m) = block n ks gs g
