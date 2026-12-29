{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33I, closed cases with texts and replies written by hand: two places in one text, counts that are too
-- small or too large, headers of other requests with the same first row, and a place that isn't there beside
-- one that is.
module CA33I.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (map)
open import CA22B.Text using (Symbol ; end ; d0 ; read ; write)
open import CA23G.Cursor using (ask)
open import CA29C.Controls using (one ; two)
open import CA30I.Reader using (shown ; after)
open import CA32I.Codec using (put)
open import CA32I.Controls using (fork ; fork-numbers ; tied ; free ; text-after)
open import CA32I.Saved using (Code ; code ; Here ; restore) renaming (malformed to not-one ; other-version to not-this)
open import CA32T.Controls using (across ; one-first)
open import CA32T.Reader using (fresh)
open import CA33I.Together

-- All answers from each place on. `nothing` for a place that isn't there
rests : (c : Code) (f : Nat) (δ : Decisions) → List Symbol → Unfit ⊎ List (Maybe (List (List Bool)))
rests c f δ t = by (opened c f δ t)
  where
  from : Maybe (Here c f δ) → Maybe (List (List Bool))
  from nothing  = nothing
  from (just s) = just (ask (shown f) (after f) 9 (just s))
  by : Unfit ⊎ List (Maybe (Here c f δ)) → Unfit ⊎ List (Maybe (List (List Bool)))
  by (inl r)  = inl r
  by (inr hs) = inr (map from hs)

------------------------------------------------------------------------
-- 1. Two places of CA32I's plan `fork`. The header is version 2, the plan, fuel 5 and no first decision. Then come how many places, and each:
-- one choice (`one` is 0, then 1), and the row with its last bit in front.

fork-header left right : List Nat
fork-header = 2 ∷ (fork-numbers ++ 5 ∷ 0 ∷ [])
left  = 1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ []
right = 1 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 1 ∷ 1 ∷ []

both : List Nat
both = fork-header ++ 2 ∷ (left ++ right)

spots-of-both : List Spot
spots-of-both = spot ((one , false) ∷ []) (false ∷ true ∷ []) ∷ spot ((one , true) ∷ []) (true ∷ true ∷ []) ∷ []

by-hand : encode (bundle (header this-version fork 5 []) spots-of-both) ≡ write both
by-hand = refl

goes-on : rests fork 5 [] (write both) ≡ inr (just ((true ∷ false ∷ []) ∷ (true ∷ []) ∷ []) ∷ just ((true ∷ []) ∷ []) ∷ [])
goes-on = refl

-- Two numbers of rows, one that has no row, and one again. The keys are in the other order than the plan's. Row 1 has `one` = 0 and `two` = 1.
by-number : rests across 2 [] (text-of-rows across 2 [] (fresh across 2 [] 2 (snd one-first) 1) 1 (1 ∷ 4 ∷ 3 ∷ 1 ∷ []))
          ≡ inr (just ((true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) ∷ just ((true ∷ true ∷ []) ∷ []) ∷ just ((true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) ∷ [])
by-number = refl

------------------------------------------------------------------------
-- 2. The number of places has to be right. All other numbers stay.

counts : (rests fork 5 [] (write (fork-header ++ 1 ∷ (left ++ right))) ≡ inl malformed)      -- one fewer: the second place is extra data
       × ((rests fork 5 [] (write (fork-header ++ 3 ∷ (left ++ right))) ≡ inl malformed)     -- one more: the third place is missing
       × ((rests fork 5 [] (write (fork-header ++ 2 ∷ left)) ≡ inl malformed)                -- the text ends behind the first place
       × (rests fork 5 [] (write fork-header) ≡ inl malformed)))                             -- and before the number
counts = refl , (refl , (refl , refl))

-- The number itself is cut: 10 places, and then 1. Both texts are read as numbers, but only one is written so.
spelled-otherwise : (read (d0 ∷ write both) ≡ both) × ((rests fork 5 [] (d0 ∷ write both) ≡ inl malformed) × (rests fork 5 [] (write both ++ end ∷ []) ≡ inl malformed))
spelled-otherwise = refl , (refl , refl)

------------------------------------------------------------------------
-- 3. The header is for all places. CA32I's `free` and `tied` have the same first row, and other answers behind it.

first-row last-row middle-row : List Nat
first-row  = 0 ∷ 2 ∷ 0 ∷ 0 ∷ []
middle-row = 0 ∷ 2 ∷ 0 ∷ 1 ∷ []
last-row   = 0 ∷ 2 ∷ 1 ∷ 1 ∷ []

with-header : Nat → Code → Nat → List Nat → List Nat → List Symbol
with-header v c f δ zs = write (v ∷ put code c (f ∷ (δ ++ zs)))

two-rows : List Nat
two-rows = 2 ∷ (first-row ++ last-row)

own-header : rests tied 5 [] (with-header 2 tied 5 (0 ∷ []) two-rows) ≡ inr (just ((false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) ∷ just ((true ∷ true ∷ []) ∷ []) ∷ [])
own-header = refl

-- Another plan, fuel, first decision (`two` is 1) or version. It is refused also if no place is in it.
other-headers : (rests tied 5 [] (with-header 2 free 5 (0 ∷ []) two-rows) ≡ inl other-plan)
              × ((rests tied 5 [] (with-header 2 tied 4 (0 ∷ []) two-rows) ≡ inl other-run)
              × ((rests tied 5 [] (with-header 3 tied 5 (0 ∷ []) two-rows) ≡ inl other-version)
              × ((rests tied 5 [] (with-header 2 free 5 (0 ∷ []) (0 ∷ [])) ≡ inl other-plan) × (rests tied 5 [] (with-header 2 tied 5 (0 ∷ []) (0 ∷ [])) ≡ inr []))))
other-headers = refl , (refl , (refl , (refl , refl)))

------------------------------------------------------------------------
-- 4. A place that isn't there is no fault of the text. `tied` has no row 1 0, and the places on both sides stand.

one-missing : rests tied 5 [] (with-header 2 tied 5 (0 ∷ []) (3 ∷ (first-row ++ (middle-row ++ last-row))))
            ≡ inr (just ((false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) ∷ nothing ∷ just ((true ∷ true ∷ []) ∷ []) ∷ [])
one-missing = refl

-- One bit of the row is changed, and it is the place of another answer. It is accepted: nobody can see from the text what was read.
another-place : rests free 5 [] (with-header 2 free 5 (0 ∷ []) (1 ∷ middle-row)) ≡ inr (just ((true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) ∷ [])
another-place = refl

------------------------------------------------------------------------
-- 5. No reader takes the other's text.

other-kind : (restore fork 5 [] (write both) ≡ inl not-one) × ((restore fork 5 [] (write (fork-header ++ left)) ≡ inl not-this)
           × (rests fork 5 [] (write (1 ∷ (fork-numbers ++ 5 ∷ 0 ∷ left))) ≡ inl malformed))
other-kind = refl , (refl , refl)
