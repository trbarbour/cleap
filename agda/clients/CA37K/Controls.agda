{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37K, closed cases for single ledgers, with numbers written by hand.
module CA37K.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA32D.Many using (if-gaining)
open import CA32R.Combined using (many-bounds)
open import CA36K.Controls using (five-blocks ; sizes ; its-own ; one-more ; b₀ ; b₁ ; b₂)
open import CA37K.Recall

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. CA36K's five blocks. The two known triples give 15. With one more answer the new choice gives only 16.

noted-then : Memory 5
noted-then = memory (recalled if-gaining sizes (nothing-yet its-own) its-own)

client-alone : (many-bounds if-gaining sizes its-own ≡ from-to 15 15) × (many-bounds if-gaining sizes one-more ≡ from-to 15 16)
client-alone = refl , refl

-- What was noted is used again.
remembered : between (recalled if-gaining sizes noted-then one-more) ≡ from-to 15 15
remembered = refl

-- **Nobody looked before the last answer, so there is nothing to recall.** Noting it again after that doesn't help.
never-seen : (between (recalled if-gaining sizes (nothing-yet one-more) one-more) ≡ from-to 15 16)
           × (between (recalled if-gaining sizes (memory (recalled if-gaining sizes (nothing-yet one-more) one-more)) one-more) ≡ from-to 15 16)
never-seen = refl , refl

-- `looked` hands on what this look noted, and not what the one before it noted.
handed-on : between (recalled if-gaining sizes (memory (looked if-gaining sizes (look-is (from-to 0 99) (nothing-yet its-own)) its-own)) one-more) ≡ from-to 15 15
handed-on = refl

------------------------------------------------------------------------
-- 2. A family and its questions

module Of (as : Family (Block j) n) where
  numbers-of : Family Nat n
  numbers-of = each tuples as

  open Solve joint tuples as numbers-of using (solved)

  after : List (Question n) → Ledger n → Ledger n
  after []       t = t
  after (q ∷ qs) t = after qs (solved t q)

  look-at : Memory n → Ledger n → Look n
  look-at = recalled if-gaining numbers-of

  client-at : Ledger n → Limits
  client-at = many-bounds if-gaining numbers-of

------------------------------------------------------------------------
-- 3. The memory is better than the best number. Six blocks of five bits show 29 rows. All pairs are known, and two triples come one after the other. The
-- client reads 30 each time. A choice from before the triples is worth more than the new one after them, and with it the last look gives 29.

private
  p₀ p₁ p₂ p₃ p₄ : Var 5
  p₀ = inl tt
  p₁ = inr (inl tt)
  p₂ = inr (inr (inl tt))
  p₃ = inr (inr (inr (inl tt)))
  p₄ = inr (inr (inr (inr (inl tt))))

  five-bits : List (Atom 5) → Block 5
  five-bits cs = block 5 (((((tt , p₄) , p₃) , p₂) , p₁) , p₀) cs

  c₀ c₁ c₂ c₃ c₄ c₅ : Var 6
  c₀ = inl tt
  c₁ = inr (inl tt)
  c₂ = inr (inr (inl tt))
  c₃ = inr (inr (inr (inl tt)))
  c₄ = inr (inr (inr (inr (inl tt))))
  c₅ = inr (inr (inr (inr (inr (inl tt)))))

six-blocks : Family (Block 5) 6
six-blocks = (((((tt , five-bits (p₁ ≐ p₄ ∷ [])) , five-bits (p₃ ≢ p₄ ∷ p₂ is true ∷ [])) , five-bits (p₄ ≢ p₀ ∷ p₃ is true ∷ [])) , five-bits (p₃ ≐ p₀ ∷ p₄ ≐ p₁ ∷ []))
             , five-bits (p₀ ≢ p₁ ∷ [])) , five-bits (p₁ ≢ p₄ ∷ p₄ ≐ p₀ ∷ [])

module Six = Of six-blocks

six-pairs : Ledger 6
six-pairs = Six.after (pair c₀ c₁ ∷ pair c₀ c₂ ∷ pair c₀ c₃ ∷ pair c₀ c₄ ∷ pair c₀ c₅ ∷ pair c₁ c₂ ∷ pair c₁ c₃ ∷ pair c₁ c₄ ∷ pair c₁ c₅ ∷ pair c₂ c₃ ∷ pair c₂ c₄ ∷ pair c₂ c₅ ∷ pair c₃ c₄ ∷ pair c₃ c₅ ∷ pair c₄ c₅ ∷ [])
              (fresh Six.numbers-of)

first-answer second-answer : Ledger 6
first-answer  = Six.after (triple c₂ c₃ c₄ ∷ []) six-pairs
second-answer = Six.after (triple c₃ c₅ c₄ ∷ []) first-answer

by-number : (highest (Six.client-at six-pairs) ≡ 30) × ((highest (Six.client-at first-answer) ≡ 30) × (highest (Six.client-at second-answer) ≡ 30))
by-number = refl , refl , refl

-- The look at the pairs notes four earlier blocks for c₄. The look after both answers finds them worth more than its own choice.
noted-pairs : Memory 6
noted-pairs = memory (Six.look-at (nothing-yet six-pairs) six-pairs)

by-memory : (highest (between (Six.look-at noted-pairs first-answer)) ≡ 30) × (highest (between (Six.look-at noted-pairs second-answer)) ≡ 29)
by-memory = refl , refl

-- Without a look before the answers there is only the new choice.
no-look-before : highest (between (Six.look-at (nothing-yet second-answer) second-answer)) ≡ 30
no-look-before = refl

------------------------------------------------------------------------
-- 4. A new pair. Four blocks of three bits, and five of the six pairs. The sixth one changes the plan, and what was noted is worth less in the new one. So
-- a memory alone gets wider, and the best number beside it doesn't.

private
  q₀ q₁ q₂ : Var 3
  q₀ = inl tt
  q₁ = inr (inl tt)
  q₂ = inr (inr (inl tt))

  three-bits : List (Atom 3) → Block 3
  three-bits cs = block 3 (((tt , q₂) , q₁) , q₀) cs

  d₀ d₁ d₂ d₃ : Var 4
  d₀ = inl tt
  d₁ = inr (inl tt)
  d₂ = inr (inr (inl tt))
  d₃ = inr (inr (inr (inl tt)))

four-blocks : Family (Block 3) 4
four-blocks = (((tt , three-bits (q₁ is false ∷ q₀ is false ∷ [])) , three-bits (q₀ ≢ q₂ ∷ q₁ ≐ q₀ ∷ [])) , three-bits (q₁ is true ∷ [])) , three-bits (q₂ is true ∷ q₀ ≐ q₁ ∷ [])

module Four = Of four-blocks

five-pairs all-six : Ledger 4
five-pairs = Four.after (pair d₀ d₃ ∷ pair d₀ d₁ ∷ pair d₁ d₂ ∷ pair d₁ d₃ ∷ pair d₂ d₃ ∷ []) (fresh Four.numbers-of)
all-six    = Four.after (pair d₀ d₂ ∷ []) five-pairs

noted-five : Look 4
noted-five = Four.look-at (nothing-yet five-pairs) five-pairs

new-pair : (highest (between noted-five) ≡ 6) × (highest (between (Four.look-at (memory noted-five) all-six)) ≡ 7)
new-pair = refl , refl

number-beside : highest (between (looked if-gaining Four.numbers-of noted-five all-six)) ≡ 6
number-beside = refl

------------------------------------------------------------------------
-- 5. Names in another order. A name that isn't in its old place is looked for, also behind the end of the note, and one that isn't noted wasn't taken. So
-- are the blocks that a note is for.

private
  shares : Var 4 → Var 4 × Cell 4
  shares a = a , cell 1 1 []

  first-two : Note 4
  first-two = (d₀ , true) ∷ (d₁ , false) ∷ []

moved : (again first-two first-two (shares d₁ ∷ shares d₀ ∷ []) ≡ false ∷ true ∷ [])
      × (again first-two first-two (shares d₃ ∷ shares d₂ ∷ shares d₀ ∷ shares d₁ ∷ []) ≡ false ∷ false ∷ true ∷ false ∷ [])
moved = refl , refl

moved-block : (for-one ((tt , (d₀ , first-two)) , (d₁ , [])) d₀ (d₁ , []) ≡ first-two) × (for-one ((tt , (d₀ , first-two)) , (d₁ , [])) d₂ (d₁ , []) ≡ [])
moved-block = refl , refl
