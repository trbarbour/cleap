{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H, closed cases with numbers written by hand. No other module imports this one.
module CA36H.Controls where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger ; fresh)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA32P.Escape using (six-pairs ; four-triples ; p₁ ; p₂ ; p₃ ; p₄)
open import CA32E.Right using (answered-with)
open import CA33D.Controls using (planes ; known-with)
open import CA35D.Controls using (triangle ; four-times ; in-a-row)
open import CA35K.Controls using () renaming (p₀ to a₀ ; p₁ to a₁ ; p₂ to a₂ ; p₃ to b₀ ; p₄ to b₁ ; p₅ to c₀)
open import CA34H.Cliques using (names)
open import CA35D.Triples using (Verdict ; number-is ; uncovered ; lacking ; four ; verdict)
open import CA15C.Finite using (size)
open import CA36H.Carried

private variable
  j n : Nat

-- What is lacking, if that is what the fresh test says
lacks : Verdict n → Nat
lacks (lacking q qs)  = size (q ∷ qs)
lacks (number-is _)   = 0
lacks (uncovered _ _) = 0

-- Some looks, each after some more questions were answered
followed-by : Family (Block j) n → List (List (Question n) × How) → Carried n
followed-by as = from [] (untouched (each tuples as))
  where
  from : List (Question _) → Carried _ → List (List (Question _) × How) → Carried _
  from asked c []                = c
  from asked c ((qs , how) ∷ ls) = from (asked ++ qs) (looked (each tuples as) (known-with as (asked ++ qs)) how c) ls

-- The fresh test after the same questions
afresh : Family (Block j) n → List (Question n) → Verdict n
afresh as qs = verdict (each tuples as) (known-with as qs)

------------------------------------------------------------------------
-- 1. A zero that comes late. x is 0, y is 0, x and y differ, and a block that shows everything. The first three are the only ones that share nothing.
-- While that isn't known, the group of four stays open. The zero closes the group and ends the count: 10 + 3 - 9.

not-yet : followed-by triangle ((six-pairs , glance) ∷ []) ≡ adding 9 13 (triple p₁ p₂ p₃ ∷ []) (four p₁ p₂ p₃ p₄ ∷ [])
not-yet = refl

late-zero : followed-by triangle ((six-pairs , glance) ∷ (triple p₁ p₂ p₃ ∷ [] , glance) ∷ []) ≡ counted 4
late-zero = refl

-- A look at an unchanged ledger, of either kind, changes nothing.
unchanged : (followed-by triangle ((six-pairs , glance) ∷ ([] , glance) ∷ ([] , sweep) ∷ ([] , glance) ∷ []) ≡ followed-by triangle ((six-pairs , glance) ∷ []))
          × (followed-by triangle ((six-pairs ++ four-triples , sweep) ∷ ([] , glance) ∷ []) ≡ counted 4)
unchanged = refl , refl

------------------------------------------------------------------------
-- 2. Four that are too close. x is 0, x and y agree, y and z agree, z is 1. With the fourth triple it is known that each three share something.

named-late : (followed-by in-a-row ((six-pairs , sweep) ∷ (triple p₁ p₂ p₃ ∷ triple p₁ p₂ p₄ ∷ triple p₁ p₃ p₄ ∷ [] , sweep) ∷ []) ≡ adding 12 19 (triple p₂ p₃ p₄ ∷ []) (four p₁ p₂ p₃ p₄ ∷ []))
           × (followed-by in-a-row ((six-pairs , sweep) ∷ (triple p₁ p₂ p₃ ∷ triple p₁ p₂ p₄ ∷ triple p₁ p₃ p₄ ∷ [] , sweep) ∷ (triple p₂ p₃ p₄ ∷ [] , glance) ∷ []) ≡ never (four p₁ p₂ p₃ p₄))
named-late = refl , refl

-- The reasons can differ before all pairs are known. The same block four times, and only the triples are answered: the fresh test names the
-- four already. What is carried still waits for the pairs. Neither has a number.
earlier-reasons : (afresh four-times four-triples ≡ uncovered (four p₁ p₂ p₃ p₄) []) × (owing (followed-by four-times ((four-triples , glance) ∷ [])) ≡ 6)
earlier-reasons = refl , refl

------------------------------------------------------------------------
-- 3. Empty pairs. Six planes in 4 by 4 by 4 points, three in the first direction, two in the second and one in the third. At first not even the parallel
-- ones are known to be apart, so the fresh test lacks 15 pairs and 20 triples. Four empty pairs take 14 triples with them. In what is carried no triple
-- was listed yet.

every-pair : List (Question 6)
every-pair = pairs-of (names (everyone 6))

parallel : List (Question 6)
parallel = pair a₀ a₁ ∷ pair a₀ a₂ ∷ pair a₁ a₂ ∷ pair b₀ b₁ ∷ []

-- The six triples of three directions, but one
five : List (Question 6)
five = triple a₀ b₀ c₀ ∷ triple a₀ b₁ c₀ ∷ triple a₁ b₀ c₀ ∷ triple a₁ b₁ c₀ ∷ triple a₂ b₀ c₀ ∷ []

from-nothing : List (Question 6) → Ledger 6
from-nothing qs = answered-with joint tuples planes (each tuples planes) qs (fresh (each tuples planes))

look-at : How → List (Question 6) → Carried 6 → Carried 6
look-at how qs = looked (each tuples planes) (from-nothing qs) how

empty-pairs : (lacks (verdict (each tuples planes) (from-nothing [])) ≡ 35) × ((lacks (verdict (each tuples planes) (from-nothing parallel)) ≡ 17) × (owing (look-at sweep parallel (untouched (each tuples planes))) ≡ 11))
empty-pairs = refl , refl , refl

-- When the last pair is answered, the six triples of three directions are listed, and no group of four.
all-pairs-known : owing (look-at glance every-pair (untouched (each tuples planes))) ≡ 6
all-pairs-known = refl

------------------------------------------------------------------------
-- 4. Two ways to look. Five of the six triples are answered. The last member's triples come first, and the one that is missing is the first of them. A glance stops there.
-- A sweep counts one. Both have the number after the sixth, that is 58.
six-open : Carried 6
six-open = look-at glance every-pair (untouched (each tuples planes))

two-ways : (owing (look-at glance (every-pair ++ five) six-open) ≡ 6) × ((owing (look-at sweep (every-pair ++ five) six-open) ≡ 1) × (lacks (verdict (each tuples planes) (from-nothing (every-pair ++ five))) ≡ 1))
two-ways = refl , refl , refl

both-the-same : (look-at glance (every-pair ++ triple a₂ b₁ c₀ ∷ five) six-open ≡ counted 58) × (look-at sweep (every-pair ++ triple a₂ b₁ c₀ ∷ five) six-open ≡ counted 58)
both-the-same = refl , refl
