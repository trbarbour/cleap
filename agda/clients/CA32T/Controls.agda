{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32T, closed cases. A plan draws `two` before `one`, and a request names them the other way round.
-- The text of row 1 is written by hand here, and it is of the answer after two others. Then the smallest cases
-- in which the number of a row isn't its place in the search, and what another process may differ in.
module CA32T.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions ; mapMaybe)
open import CA14C.Program using (Keys ; var ; _≐_ ; map)
open import CA22B.Text using (Symbol ; write)
open import CA29C.Controls using (one ; two ; three)
open import CA31I.Exact using (state-at)
open import CA32I.Saved
open import CA32T.Reader
open import CA32T.Right using (by-number)

Request : Set
Request = Σ Nat Keys

-- The replies to some numbers in chunks of two, with one level kept: the results, and the texts
told : Request → (c : Code) → Nat → Decisions → List Nat → List (Maybe (List Bool × List Symbol))
told (m , ws) c f δ ks = map (mapMaybe λ t → snd (snd (fst t)) , snd t) (numbered c f δ m ws (fresh c f δ m ws 1) 1 ks)

text-of-row : Request → (c : Code) → Nat → Decisions → Nat → Maybe (List Symbol)
text-of-row (m , ws) c f δ k = mapMaybe snd (by-number c f δ m ws k)

-- The text of the answer after `q` others: what a reader in the order of the search writes
text-of-answer : (c : Code) → Nat → Decisions → Nat → Maybe (List Symbol)
text-of-answer c f δ q = mapMaybe (store c f δ) (state-at f δ (meaning c) q)

-- Another process: it reads `n` answers from the text on, and then rows by their numbers for its own keys.
resumed : Request → (c : Code) → Nat → Decisions → Nat → List Nat → Maybe (List Symbol) → Maybe (Refusal ⊎ (List (List Bool) × List (Maybe (List Bool × List Symbol))))
resumed (m , ws) c f δ n ks = mapMaybe λ t → by (restored c f δ m ws 1 t)
  where
  by : Refusal ⊎ Reader c f δ m ws 1 → Refusal ⊎ (List (List Bool) × List (Maybe (List Bool × List Symbol)))
  by (inl r) = inl r
  by (inr r) = inr (read-on c f δ m ws n r , map (mapMaybe λ t → snd (snd (fst t)) , snd t) (fst (selected c f δ m ws r ks)))

------------------------------------------------------------------------
-- 1. The keys in the other order

across : Code
across = block 2 (two , one , tt) [] (var (inl tt) ∷ var (inr (inl tt)) ∷ [])

one-first two-first : Request
one-first = 2 , (one , two , tt)
two-first = 2 , (two , one , tt)

-- Version 1; one node: a block of 2 names, `two` and `one`, no guard, 2 terms; fuel 2, nothing decided, no choice; the row 1 0, its last bit in front.
by-hand : List Symbol
by-hand = write (1 ∷ 1 ∷ (0 ∷ 2 ∷ (2 ∷ 0 ∷ 1 ∷ []) ++ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 2 ∷ 3 ∷ []) ++ 2 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ [])

-- Row 1 has `one` = 0 and `two` = 1. A miss has no text.
row-one : told one-first across 2 [] (1 ∷ 4 ∷ []) ≡ just (true ∷ false ∷ [] , by-hand) ∷ nothing ∷ []
row-one = refl

-- The other process requests no key at all, and reads on from the text.
goes-on : resumed (0 , tt) across 2 [] 9 [] (just by-hand) ≡ just (inr ((true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ [] , []))
goes-on = refl

-- Or it requests the keys in the plan's order. There the same row is number 2, and its text is the same.
own-order : resumed two-first across 2 [] 1 (2 ∷ []) (just by-hand) ≡ just (inr ((true ∷ false ∷ []) ∷ [] , just (true ∷ false ∷ [] , by-hand) ∷ []))
own-order = refl

------------------------------------------------------------------------
-- 2. WRONG ON PURPOSE: the number of a row is taken for the number of answers before it.

number-as-place : (c : Code) → Nat → Decisions → Nat → Maybe (List Symbol)
number-as-place = text-of-answer

-- Row 1 is the answer after two others, and row 2 is the one after one other.
crossed : (text-of-row one-first across 2 [] 1 ≡ number-as-place across 2 [] 2) × (text-of-row one-first across 2 [] 2 ≡ number-as-place across 2 [] 1)
crossed = refl , refl

wrong-suffix : resumed (0 , tt) across 2 [] 9 [] (number-as-place across 2 [] 1) ≡ just (inr ((false ∷ true ∷ []) ∷ (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ [] , []))
wrong-suffix = refl

-- For the plan's own order it isn't noticed.
same-order : map (text-of-row two-first across 2 []) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ map (number-as-place across 2 []) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
same-order = refl

------------------------------------------------------------------------
-- 3. A key that the plan doesn't draw. Both values have a row, and the search has one answer. So two numbers have one text.

nothing-drawn : Code
nothing-drawn = block 0 tt [] []

one-place : (text-of-row (1 , (one , tt)) nothing-drawn 0 [] 0 ≡ text-of-row (1 , (one , tt)) nothing-drawn 0 [] 1)
          × ((text-of-row (1 , (one , tt)) nothing-drawn 0 [] 1 ≡ number-as-place nothing-drawn 0 [] 0) × (number-as-place nothing-drawn 0 [] 1 ≡ nothing))
one-place = refl , (refl , refl)

-- A key that the plan draws and nobody requests has 0 in every row. So not every answer has a number, and each has a text.
not-requested : (map (text-of-row (1 , (one , tt)) across 2 []) (0 ∷ 1 ∷ 2 ∷ []) ≡ text-of-answer across 2 [] 0 ∷ text-of-answer across 2 [] 1 ∷ nothing ∷ [])
not-requested = refl

------------------------------------------------------------------------
-- 4. Splits, a name twice, and a first decision

forked : Code
forked = split three across (split one (block 2 (two , two , tt) [] (var (inl tt) ∷ [])) (block 1 (two , tt) (var (inl tt) ≐ var (inl tt) ∷ []) (var (inl tt) ∷ [])))

each-way : (map (text-of-row (3 , (one , two , three , tt)) forked 3 []) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ [])
             ≡ map (text-of-answer forked 3 []) (0 ∷ 4 ∷ 2 ∷ 5 ∷ 1 ∷ 6 ∷ 3 ∷ 7 ∷ 8 ∷ []))
         × (map (text-of-row (2 , (one , two , tt)) forked 3 ((three , true) ∷ [])) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ map (text-of-answer forked 3 ((three , true) ∷ [])) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []))
each-way = refl , refl

------------------------------------------------------------------------
-- 5. The other process has to have the same plan, fuel and first decisions. More fuel would give the same rows here.

elsewhere : (resumed one-first across 3 [] 9 [] (just by-hand) ≡ just (inl other-run)) × ((resumed one-first across 2 ((three , true) ∷ []) 9 [] (just by-hand) ≡ just (inl other-run))
          × (resumed one-first (block 2 (two , one , tt) [] (var (inl tt) ∷ [])) 2 [] 9 [] (just by-hand) ≡ just (inl other-plan)))
elsewhere = refl , (refl , refl)
