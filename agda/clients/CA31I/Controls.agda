{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31I, closed cases with replies and numbers written by hand: both sides of a split, a decision
-- or a choice that was changed, a status that a place doesn't have, and the writes of a return.
module CA31I.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; Status ; exhausted ; cut ; mapMaybe)
open import CA14C.Program using (Guards ; var ; bit ; _≐_)
open import CA19B.Plan using (Plan ; block ; split ; Route)
open import CA23G.Cursor using (ask)
open import CA29C.Controls using (behind ; one ; two ; three ; four ; five ; up-to-five ; three-blocks ; names-of ; nine ; decided-true ; up-to-eight ; pair)
open import CA30I.Controls using (chain ; long-names ; repeats)
open import CA30I.Cost using (making)
open import CA30I.Known
open import CA30I.Reader
open import CA31I.Cost
open import CA31I.Exact
open import CA31I.Place

------------------------------------------------------------------------
-- 1. Both sides of a split. Each side has rows for `two` and `one`; on the right the row has to be 1 1.

fork : Plan (List Bool)
fork = split one (block 2 (two , one , tt) [] (names-of 2)) (block 2 (two , one , tt) (var (inl tt) ≐ bit true ∷ []) (names-of 2))

saved : Nat → Maybe Slip
saved q = mapMaybe (λ s → written-out 5 [] (save 5 [] fork s)) (state-at 5 [] fork q)

rest : {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) → Maybe (Place f δ p) → List A
rest f δ p nothing  = []
rest f δ p (just x) = ask (shown f) (after f) 9 (back f δ p x)

fork-replies : read 5 [] fork 9 ≡ (false ∷ false ∷ []) ∷ (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []
fork-replies = refl

-- What is saved after 0, 1, 2 and 3 replies. The last bit of a row stands first.
slips : (saved 0 ≡ just (slip 5 [] ((one , false) ∷ []) (false ∷ false ∷ []))) × (saved 1 ≡ just (slip 5 [] ((one , false) ∷ []) (false ∷ true ∷ [])))
      × (saved 2 ≡ just (slip 5 [] ((one , true) ∷ []) (true ∷ true ∷ []))) × (saved 3 ≡ nothing)
slips = refl , refl , refl , refl

left-place right-place : Place 5 [] fork
left-place  = place ((one , false) ∷ []) (false ∷ true ∷ [])
right-place = place ((one , true) ∷ []) (true ∷ true ∷ [])

both-sides : (rest 5 [] fork (just left-place) ≡ (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) × (rest 5 [] fork (just right-place) ≡ (true ∷ true ∷ []) ∷ [])
both-sides = refl , refl

------------------------------------------------------------------------
-- 2. The opposite choice. The row of one side isn't a row of the other one.

crossed : (back 5 [] fork (place ((one , true) ∷ []) (false ∷ true ∷ [])) ≡ nothing) × (back 5 [] fork (place ((one , false) ∷ []) (true ∷ true ∷ [])) ≡ nothing)
crossed = refl , refl

-- Choices that don't fit the plan, a row that is too short, and one that is too long
misfits : (back 5 [] fork (place [] (false ∷ true ∷ [])) ≡ nothing) × (back 5 [] fork (place ((two , false) ∷ []) (false ∷ true ∷ [])) ≡ nothing)
        × (back 5 [] fork (place ((one , false) ∷ []) (true ∷ [])) ≡ nothing) × (back 5 [] fork (place ((one , false) ∷ []) (false ∷ true ∷ true ∷ [])) ≡ nothing)
misfits = refl , refl , refl , refl

-- Two states that are kept, one on each side. Their types say which side it is.
on-the-left : Held 5 [] fork ((one , false) ∷ [])
on-the-left = held _ (refl , 1 , refl)
on-the-right : Held 5 [] fork ((one , true) ∷ [])
on-the-right = held _ (refl , 2 , refl)

------------------------------------------------------------------------
-- 3. A changed decision. The first decisions are part of a slip, since a block's row can fit without them.

wide : Plan (List Bool)
wide = block 2 (one , two , tt) [] (names-of 2)

after-one : Slip
after-one = slip 5 [] [] (true ∷ false ∷ [])

-- The slip is of the search without decisions. With `two` decided as true the same row is there, but less is left.
unseen-change : (rest 5 [] wide (admit 5 [] wide after-one) ≡ (false ∷ true ∷ []) ∷ (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ [])
              × (rest 5 ((two , true) ∷ []) wide (just (place [] (true ∷ false ∷ []))) ≡ (false ∷ true ∷ []) ∷ (true ∷ true ∷ []) ∷ [])
              × (admit 5 ((two , true) ∷ []) wide after-one ≡ nothing) × (admit 4 [] wide after-one ≡ nothing)
unseen-change = refl , refl , refl , refl

-- A decision about a name of a split: then the choice isn't free any more.
decided-split : back 5 ((one , false) ∷ []) fork (place ((one , false) ∷ []) (false ∷ true ∷ [])) ≡ nothing
decided-split = refl

-- The same decisions twice, the newer one hidden: other data, so refused, though the replies would be equal
hidden-decision : admit 5 ((two , true) ∷ (two , false) ∷ []) wide (slip 5 ((two , true) ∷ []) [] (true ∷ false ∷ [])) ≡ nothing
hidden-decision = refl

------------------------------------------------------------------------
-- 4. Status. With fuel 6 the block of five names isn't paid. After it, nothing is left that is cut.

after-the-cut : (mapMaybe (still 6) (state-at 6 [] three-blocks 2) ≡ just exhausted) × (ends 6 [] three-blocks ≡ cut) × (mapMaybe (still 6) (state-at 6 [] three-blocks 1) ≡ just cut)
after-the-cut = refl , refl , refl

------------------------------------------------------------------------
-- 5. Writes of one return: the first decisions, and then one for each choice

writes : Decisions → Plan (List Bool) → Route → Nat × Maybe Nat
writes δ p π = making δ , along (known δ) p π

trues : List ID → Route
trues []       = []
trues (i ∷ is) = (i , true) ∷ trues is

splits : List ID
splits = long-names 20 5 (up-to-five 0)

-- One block and no decision: nothing to write. Eight decisions: all of them, at each return
one-block : (writes [] wide [] ≡ (0 , just 0)) × (writes (decided-true 8 (up-to-eight 20)) wide [] ≡ (180 , just 0))
one-block = refl , refl
-- Behind five splits, and behind one of them
behind-five : (writes [] (chain splits) (trues splits) ≡ (0 , just 109)) × (writes [] (chain splits) ((behind 20 one , false) ∷ []) ≡ (0 , just 0))
behind-five = refl , refl
-- One return to each of the six blocks, against 218 writes for reading them all with one index
six-ways : List ID → List Route
six-ways []       = [] ∷ []
six-ways (i ∷ is) = ((i , false) ∷ []) ∷ each-behind (six-ways is)
  where
  each-behind : List Route → List Route
  each-behind []       = []
  each-behind (π ∷ πs) = ((i , true) ∷ π) ∷ each-behind πs
six-returns : returns [] (six-ways splits) ≡ 411
six-returns = refl
-- And three returns to one block after eight decisions, where a kept index has 180
three-returns : returns (decided-true 8 (up-to-eight 20)) ([] ∷ [] ∷ [] ∷ []) ≡ 540
three-returns = refl
