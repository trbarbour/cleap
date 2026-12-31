{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K, a closed case for one ledger, with numbers written by hand. Five blocks of four bits show 15 rows together: all but the one in which only
-- the first bit is 1. The oldest block has the place 0.
--   All pairs and two triples are known. Then the limits of the client's choice `if-gaining` meet at 15. One more answer, for the three
-- oldest blocks, and the upper limit is 16. The answer makes room for block 2 in the choice for block 0, and block 2 keeps block 3 out, which would
-- save more. With `all-earlier` the limits are 15 and 16 both times.
--   The whole histories are in Histories.agda, since they take longer to check.
module CA36K.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two-tight)
open import CA32D.Many using (Choice ; if-gaining ; all-earlier)
open import CA32R.Combined using (many-bounds)
open import CA36K.Inside
open import CA36K.Right using (module Around)

private
  four-bits : _ → Block 4
  four-bits cs = block 4 ((((tt , inr (inr (inr (inl tt)))) , inr (inr (inl tt))) , inr (inl tt)) , inl tt) cs

  x₀ x₁ x₂ x₃ : Var 4
  x₀ = inl tt
  x₁ = inr (inl tt)
  x₂ = inr (inr (inl tt))
  x₃ = inr (inr (inr (inl tt)))

five-blocks : Family (Block 4) 5
five-blocks = ((((tt , four-bits (x₃ is true ∷ [])) , four-bits (x₂ ≢ x₁ ∷ [])) , four-bits (x₀ is false ∷ x₁ ≐ x₀ ∷ [])) , four-bits (x₀ is false ∷ [])) , four-bits (x₀ ≐ x₂ ∷ x₁ ≐ x₀ ∷ [])

b₀ b₁ b₂ b₃ b₄ : Var 5
b₄ = inl tt
b₃ = inr (inl tt)
b₂ = inr (inr (inl tt))
b₁ = inr (inr (inr (inl tt)))
b₀ = inr (inr (inr (inr (inl tt))))

sizes : Family Nat 5
sizes = each tuples five-blocks

sizes-are : sizes ≡ (((((tt , 8) , 8) , 4) , 8) , 4)
sizes-are = refl

open Solve joint tuples five-blocks sizes using (solved)

known-after : List (Question 5) → Ledger 5 → Ledger 5
known-after []       t = t
known-after (q ∷ qs) t = known-after qs (solved t q)

all-pairs : List (Question 5)
all-pairs = pair b₃ b₄ ∷ pair b₂ b₄ ∷ pair b₁ b₄ ∷ pair b₀ b₄ ∷ pair b₂ b₃ ∷ pair b₁ b₃ ∷ pair b₀ b₃ ∷ pair b₁ b₂ ∷ pair b₀ b₂ ∷ pair b₀ b₁ ∷ []

-- What the client alone knows in the end, and the same with the answer that somebody else pays
its-own one-more : Ledger 5
its-own  = known-after (all-pairs ++ (triple b₃ b₁ b₀ ∷ triple b₄ b₃ b₀ ∷ [])) (fresh sizes)
one-more = solved its-own (triple b₂ b₁ b₀)

gets-worse : (many-bounds if-gaining sizes its-own ≡ from-to 15 15) × (many-bounds if-gaining sizes one-more ≡ from-to 15 16)
gets-worse = refl , refl

steady-doesn't : (many-bounds all-earlier sizes its-own ≡ from-to 15 16) × (many-bounds all-earlier sizes one-more ≡ from-to 15 16)
steady-doesn't = refl , refl

private
  open Around (val-discrete 4) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right using (TRIPLE-TELLS)
  open Two-tight (val-discrete 4) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right using (Sound ; solved-sound ; fresh-sound)

  after-sound : (qs : List (Question 5)) (t : Ledger 5) → Sound five-blocks t → Sound five-blocks (known-after qs t)
  after-sound []       t s = s
  after-sound (q ∷ qs) t s = after-sound qs (solved t q) (solved-sound five-blocks t q s)

-- The second ledger tells all that the first one tells. So the choice is why.
tells-more : Tells its-own one-more
tells-more = TRIPLE-TELLS five-blocks its-own b₂ b₁ b₀ (after-sound (all-pairs ++ (triple b₃ b₁ b₀ ∷ triple b₄ b₃ b₀ ∷ [])) (fresh sizes) (fresh-sound five-blocks))

not-steady : Steady {5} if-gaining → ⊥
not-steady s = snd (INSIDE if-gaining s sizes its-own one-more tells-more)
