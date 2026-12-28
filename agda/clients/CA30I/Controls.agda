{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30I, closed cases with numbers written by hand: names that are repeated or decided twice,
-- short and long histories, and an index that is stale. The names are CA29C's.
module CA30I.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; exhausted ; cut)
open import CA11C.Compressed using (Trie ; leaf ; at)
open import CA14C.Program using (Keys ; Bits ; Guards ; Term ; bit)
open import CA15A.Solve using (by-store)
open import CA19B.Plan using (Plan ; block ; split)
import CA23G.Reader as List-read
open import CA29C.Controls using (behind ; one ; two ; three ; four ; five ; up-to-five ; three-blocks ; names-of ; nine ; decided-true ; up-to-eight ; pair)
open import CA30I.Cost
open import CA30I.Known
open import CA30I.Reader

------------------------------------------------------------------------
-- 1. Replies

-- CA29C's plan of three blocks behind two draws, with its four answers
three-replies : (read 7 [] three-blocks 9 ≡ (false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ [])
              × (ends 7 [] three-blocks ≡ exhausted) × (read 7 [] three-blocks 3 ≡ (false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ [])
three-replies = refl , refl , refl

-- With fuel 6 the block of five names isn't paid.
middle-unpaid : (read 6 [] three-blocks 9 ≡ (false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ (true ∷ true ∷ []) ∷ []) × (ends 6 [] three-blocks ≡ cut)
middle-unpaid = refl , refl

-- A name three times in one block, behind a split on it and before a split on it again
repeats : Plan (List Bool)
repeats = split one (split one (block 3 (one , two , one , tt) [] (names-of 3)) (block 0 tt [] (names-of 0))) (block 2 (one , one , tt) [] (names-of 2))

repeated-names : (read 2 [] repeats 9 ≡ (false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) × (read 2 [] repeats 9 ≡ List-read.read 2 [] repeats 9)
               × (ends 2 [] repeats ≡ exhausted) × (ends 1 [] repeats ≡ cut)
repeated-names = refl , refl , refl , refl

-- SHADOWING. The name was decided twice, and the newest decision, `false`, counts.
shadowed : Decisions
shadowed = (one , false) ∷ (one , true) ∷ []

newest-counts : (at (known shadowed) one ≡ just false) × (read 1 shadowed repeats 9 ≡ (false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ [])
newest-counts = refl , refl

------------------------------------------------------------------------
-- 2. Prices: the different open names

price : {n : Nat} → Trie Bool → Keys n → Nat
price {n} T ks = snd (pass⁺ n (λ x → x) (retyped bit T) ks)

prices : (price (known []) (one , two , one , tt) ≡ 2) × (price (known shadowed) (one , two , one , tt) ≡ 1) × (price (known ((two , true) ∷ shadowed)) (one , two , one , tt) ≡ 0)
prices = refl , refl , refl

------------------------------------------------------------------------
-- 3. Histories. Each block has one name that is always new.

-- A split on each of these names, with a block for `false`, and the next split for `true`
chain : List ID → Plan (List Bool)
chain []       = block 1 (three , tt) [] (names-of 1)
chain (i ∷ is) = split i (block 1 (three , tt) [] (names-of 1)) (chain is)

long-names : (L n : Nat) → Keys n → List ID
long-names L zero    _        = []
long-names L (suc n) (i , is) = behind L i ∷ long-names L n is

-- Steps to write the decisions: anew for each block, and handed down
writes : Decisions → Plan (List Bool) → Nat × Nat
writes δ p = rebuilding δ p , making δ + extending (known δ) p

-- Without a split there is nothing to share.
no-split : writes (decided-true 8 (up-to-eight 20)) (block 1 (one , tt) [] (names-of 1)) ≡ (180 , 180)
no-split = pair refl refl
-- With one split, and nothing decided before it, neither
one-split : writes [] (chain (long-names 20 1 (one , tt))) ≡ (0 , 0)
one-split = pair refl refl
-- Five splits behind each other, and one split after eight decisions
five-splits : writes [] (chain (long-names 20 5 (up-to-five 0))) ≡ (411 , 218)
five-splits = pair refl refl
after-eight : writes (decided-true 8 (up-to-eight 20)) (chain (long-names 20 1 (nine , tt))) ≡ (408 , 228)
after-eight = pair refl refl

------------------------------------------------------------------------
-- 4. A STALE INDEX. The solver's rows for one position with the name `one`, by any trie

rows-by : Trie Bool → List (Bits 1)
rows-by T = by-store 1 (fst (pass⁺ 1 (λ x → x) (retyped bit T) (one , tt)))

-- On the side where `one` is true, the index of the other side has the right price and the wrong row.
-- The index of the time before the split has a wrong price and a row too many.
stale : (rows-by (known ((one , true) ∷ [])) ≡ (true , tt) ∷ []) × (rows-by (known ((one , false) ∷ [])) ≡ (false , tt) ∷ []) × (rows-by (known []) ≡ (false , tt) ∷ (true , tt) ∷ [])
      × (price (known ((one , false) ∷ [])) (one , tt) ≡ 0) × (price (known []) (one , tt) ≡ 1)
stale = refl , refl , refl , refl , refl

-- The types keep the two sides apart.
false-side : Kept ((one , false) ∷ [])
false-side = extend (start []) one false
true-side : Kept ((one , true) ∷ [])
true-side = extend (start []) one true
