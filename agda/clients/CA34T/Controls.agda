{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34T, closed cases, each computed by Agda: numbers with a repeat and misses in a text written by hand, what comes
-- back for each, references to no place, other headers, a fuel of 10^9, and the texts of CA33I and CA33T.
module CA34T.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions ; mapMaybe)
open import CA14C.Program using (Keys ; map)
open import CA22B.Text using (Symbol ; end ; write)
open import CA23G.Cursor using (ask)
open import CA30I.Reader using (shown ; after)
open import CA32I.Codec using (put)
open import CA32I.Controls using (fork ; fork-numbers)
open import CA32I.Saved using (Code ; code ; Here ; restore)
import CA32I.Saved as One
open import CA32T.Controls using (across ; one-first)
import CA33I.Together as Several
open import CA33T.Many using (rule ; Rule ; write-rows) renaming (text to text-of)
open import CA34T.Once

-- All answers from the place of each number on
all-answers : (f : Nat) → Maybe (Here fork f []) → List (List Bool)
all-answers f h = ask (shown f) (after f) 9 h

from-fork : (f : Nat) → List Nat → Refusal ⊎ List (Maybe (List (List Bool)))
from-fork f ns = seen fork f [] (all-answers f) (write ns)

from-across : List Symbol → Refusal ⊎ List (Maybe (List (List Bool)))
from-across = seen across 2 [] λ h → ask (shown 2) (after 2) 9 h

------------------------------------------------------------------------
-- 1. Four rows, and numbers with a repeat. 4 and 9 have no row.

numbers : List Nat
numbers = 9 ∷ 1 ∷ 4 ∷ 3 ∷ 1 ∷ []

asked : Rule → List Nat → List Symbol
asked = write-once across 2 [] 2 (snd one-first)

-- The keys are in the other order than the plan's: row 1 is 1 0, and row 3 is 1 1. Each has no choice, and its last bit in front.
-- Two places, and five references: a miss, place 0, a miss, place 1, and place 0 again.
by-hand : List Nat
by-hand = 3 ∷ (put code across [] ++ 2 ∷ 0 ∷ 2 ∷ (0 ∷ 2 ∷ 0 ∷ 1 ∷ []) ++ (0 ∷ 2 ∷ 1 ∷ 1 ∷ []) ++ 5 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ [])

row-1 row-3 : List (List Bool)
row-1 = (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []
row-3 = (true ∷ true ∷ []) ∷ []

each-number : List (Maybe (List (List Bool)))
each-number = nothing ∷ just row-1 ∷ nothing ∷ just row-3 ∷ just row-1 ∷ []

-- Rules: some levels, no level, one that keeps nothing, and all in one chunk
rules : List Rule
rules = rule 2 3 2 1 ∷ rule 0 0 0 0 ∷ rule 2 0 9 1 ∷ rule 1 1 1 9 ∷ []

more-keys : Keys 3
more-keys = (true ∷ true ∷ true ∷ []) , snd one-first

opaque
  unfolding encode decode

  as-text : map (λ r → asked r numbers) rules ≡ map (λ _ → write by-hand) rules
  as-text = refl

  come-back : from-across (write by-hand) ≡ inr each-number
  come-back = refl

  -- Only misses, and nothing asked. The first still has a miss for each number.
  nothing-there : (from-across (asked (rule 2 1 1 1) (4 ∷ 9 ∷ 4 ∷ [])) ≡ inr (nothing ∷ nothing ∷ nothing ∷ [])) × (from-across (asked (rule 2 1 1 1) []) ≡ inr [])
  nothing-there = refl , refl

  -- With one more key in front, that the block doesn't ask for, rows 1 and 5 are two rows with one place. CA33T writes it twice.
  two-numbers : (write-once across 2 [] 3 more-keys (rule 2 3 2 1) (5 ∷ 1 ∷ []) ≡ write (3 ∷ (put code across [] ++ 2 ∷ 0 ∷ 1 ∷ (0 ∷ 2 ∷ 0 ∷ 1 ∷ []) ++ 2 ∷ 1 ∷ 1 ∷ [])))
              × (text-of (write-rows across 2 [] 3 more-keys (rule 2 3 2 1) (5 ∷ 1 ∷ [])) ≡ write (2 ∷ (put code across [] ++ 2 ∷ 0 ∷ 2 ∷ (0 ∷ 2 ∷ 0 ∷ 1 ∷ []) ++ (0 ∷ 2 ∷ 0 ∷ 1 ∷ []))))
  two-numbers = refl , refl

------------------------------------------------------------------------
-- 2. References, in texts written by hand. CA32I's plan `fork`, and in the text its first and its last place

places-of-fork : Nat → Nat → List Nat
places-of-fork v f = v ∷ (fork-numbers ++ f ∷ 0 ∷ 2 ∷ (1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ []) ++ (1 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 1 ∷ 1 ∷ []))

with-references : Nat → List Nat → List Nat
with-references f rs = places-of-fork 3 f ++ rs

at-0 at-1 : List (List Bool)
at-0 = (true ∷ false ∷ []) ∷ (true ∷ []) ∷ []
at-1 = (true ∷ []) ∷ []

billion : Nat
billion = 1000000000

opaque
  unfolding decode

  -- 0 is a miss, 1 is place 0, and 2 is place 1. A place that nobody refers to is no fault.
  followed-rightly : (from-fork 5 (with-references 5 (4 ∷ 2 ∷ 1 ∷ 0 ∷ 2 ∷ [])) ≡ inr (just at-1 ∷ just at-0 ∷ nothing ∷ just at-1 ∷ []))
                   × (from-fork 5 (with-references 5 (1 ∷ 2 ∷ [])) ≡ inr (just at-1 ∷ []))
  followed-rightly = refl , refl

  -- 3 is place 2, which isn't there. The whole text is refused, wherever it stands, and the first wrong one is named.
  dangles : (from-fork 5 (with-references 5 (4 ∷ 2 ∷ 1 ∷ 0 ∷ 3 ∷ [])) ≡ inl (dangling 2)) × (from-fork 5 (with-references 5 (3 ∷ 3 ∷ 1 ∷ 9 ∷ [])) ≡ inl (dangling 2))
          × (from-fork 5 (3 ∷ (fork-numbers ++ 5 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ [])) ≡ inl (dangling 0))
  dangles = refl , refl , refl

  -- The number of references is one more or one less, or missing.
  counts : (from-fork 5 (with-references 5 (2 ∷ 2 ∷ [])) ≡ inl (unfit Several.malformed)) × (from-fork 5 (with-references 5 (1 ∷ 2 ∷ 1 ∷ [])) ≡ inl (unfit Several.malformed))
         × (from-fork 5 (with-references 5 []) ≡ inl (unfit Several.malformed))
  counts = refl , refl , refl

  -- The fuel is compared in one step. The header is judged before the references.
  fuels : (from-fork billion (with-references billion (1 ∷ 2 ∷ [])) ≡ inr (just at-1 ∷ [])) × (from-fork billion (with-references 999999999 (1 ∷ 2 ∷ [])) ≡ inl (unfit Several.other-run))
        × (from-fork 5 (with-references 4 (1 ∷ 9 ∷ [])) ≡ inl (unfit Several.other-run))
  fuels = refl , refl , refl

------------------------------------------------------------------------
-- 3. No reader takes the text of another step.

  other-steps : (from-across (text-of (write-rows across 2 [] 2 (snd one-first) (rule 2 3 2 1) numbers)) ≡ inl (unfit Several.malformed))
              × (from-fork 5 (places-of-fork 2 5 ++ 1 ∷ 1 ∷ []) ≡ inl (unfit Several.other-version))
              × (Several.opened across 2 [] (write by-hand) ≡ inl Several.malformed) × (restore across 2 [] (write by-hand) ≡ inl One.malformed)
  other-steps = refl , refl , refl , refl
