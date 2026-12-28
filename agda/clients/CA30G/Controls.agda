{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30G, closed cases with weights written by hand, and what goes wrong if a pair isn't turned.
-- The names are CA24K's a, b and c, of which c is the newest. A pair has the weight for `false` first.
module CA30G.Controls where

open import Kics.Base
open import CA13H.Language using (Val ; Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA13H.Store using (Store ; solve ; start)
open import CA15D.Rows using (Row)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (as-row)
open import CA24K.Controls using (a ; b ; c ; ⟪_,_⟫)
open import CA27E.Controls using (one ; only-a ; only-b)
open import CA29F.Weights using (Pair ; fibre ; whole ; hidden-sum)
open import CA30G.Exact
open import CA30G.Represent

-- The same without a turn: the pair is taken as if it were about the free name.
unturned-by : (w j : Nat) (σ : Store w) → Row w j → Pairs (free w σ) → Val j → Nat
unturned-by w j σ r P v = fibre w j σ r (placed w σ P) v

------------------------------------------------------------------------
-- 1. THE SMALLEST COUNTEREXAMPLE. One name, and the weights 1 and 2 of its OPPOSITE. If the name is
-- `false`, its opposite is `true` and weighs 2. Without a name there is no class, so nothing is smaller.

x : Var 1
x = inl tt

smallest : (signs-of 1 (start 1) (tt , (true , x)) ≡ just (tt , true)) × (fibre-by 1 1 (start 1) (as-row 1 1 (tt , x)) (tt , (true , x)) (tt , (1 , 2)) (one false) ≡ just 2)
         × (by-names 1 1 (tt , (true , x)) (tt , (1 , 2)) (tt , false) ≡ 2) × (unturned-by 1 1 (start 1) (as-row 1 1 (tt , x)) (tt , (1 , 2)) (one false) ≡ 1)
smallest = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. A SIGN REVERSAL between names. b is the opposite of a, and a is free. c is another class.

opposite : Store 3
opposite = ((tt , nothing) , just (true , just (inl tt))) , nothing

is-its-store : solve 3 (a ≢ b ∷ []) ≡ just opposite
is-its-store = refl

-- For the classes of a and of c: the weights 1 and 2 of a are the weights 2 and 1 of b, or of the opposite of a.
by-a by-b by-not-a by-not-b by-not-c : Names 3 2
by-a     = (tt , (false , a)) , (false , c)
by-b     = (tt , (false , b)) , (false , c)
by-not-a = (tt , (true , a))  , (false , c)
by-not-b = (tt , (true , b))  , (false , c)
by-not-c = (tt , (false , a)) , (true , c)

about-a about-b : Pairs 2
about-a = (tt , (1 , 2)) , (5 , 6)
about-b = (tt , (2 , 1)) , (5 , 6)

weighs : {j : Nat} → Selection 3 j → Names 3 2 → Pairs 2 → Val j → Maybe Nat
weighs {j} s = fibre-by 3 j opposite (as-row 3 j s)

reversal : (weighs only-b by-a about-a (one true) ≡ just 11) × (weighs only-b by-b about-b (one true) ≡ just 11) × (weighs only-b by-not-a about-b (one true) ≡ just 11) × (weighs only-b by-not-b about-a (one true) ≡ just 11)
         × (oriented 2 (between 2 ((tt , false) , false) ((tt , true) , false)) about-a ≡ about-b)
reversal = refl , refl , refl , refl , refl

-- b's weights taken for a's: 22 and not 11.
not-turned : (unturned-by 3 1 opposite (as-row 3 1 only-b) about-b (one true) ≡ 22) × (unturned-by 3 1 opposite (as-row 3 1 only-b) about-b (one false) ≡ 11) × (weighs only-b by-b about-b (one false) ≡ just 22)
not-turned = refl , refl , refl

-- Only one of the two alternatives carried over: a's weight for `true` goes to b's `false`, and b's `true` keeps the 2.
half-turned : Pairs 2
half-turned = (tt , (2 , 2)) , (5 , 6)

one-alternative : (weighs only-b by-b half-turned (one false) ≡ just 22) × (weighs only-b by-b half-turned (one true) ≡ just 22)
one-alternative = refl , refl

------------------------------------------------------------------------
-- 3. A HIDDEN CLASS has the sum of its two weights, whatever its sign: c here, and then the class of a and b.

hidden-class : (weighs only-b by-a about-a (one true) ≡ just 11) × (weighs only-b by-not-c about-a (one true) ≡ just 11) × (weighs (tt , c) by-b about-b (one true) ≡ just 18) × (weighs (tt , c) by-b about-a (one true) ≡ just 18)
             × (weighs {0} tt by-b about-b tt ≡ just 33) × (whole 3 opposite (placed 3 opposite about-b) ≡ 33)
hidden-class = refl , refl , refl , refl , refl , refl

-- c is seen now, and its sign counts.
seen-class : (weighs (tt , c) by-a about-a (one true) ≡ just 18) × (weighs (tt , c) by-not-c about-a (one true) ≡ just 15)
seen-class = refl , refl

------------------------------------------------------------------------
-- 4. REPEATED COORDINATES of one class, also with opposite signs, count once by any names.

repeated : (weighs ⟪ b , b ⟫ by-b about-b ((tt , true) , true) ≡ just 11) × (weighs ⟪ a , b ⟫ by-b about-b ((tt , false) , true) ≡ just 11) × (weighs ⟪ a , b ⟫ by-a about-a ((tt , false) , true) ≡ just 11)
repeated = refl , refl , refl

------------------------------------------------------------------------
-- 5. ZERO. If b weighs nothing when it is true, the tuple b = 1 weighs nothing. Without the turn the zero is on the other tuple.

b-never : Pairs 2
b-never = (tt , (3 , 0)) , (5 , 6)

zero-weight : (weighs only-b by-b b-never (one true) ≡ just 0) × (weighs only-b by-b b-never (one false) ≡ just 33)
            × (unturned-by 3 1 opposite (as-row 3 1 only-b) b-never (one true) ≡ 33) × (unturned-by 3 1 opposite (as-row 3 1 only-b) b-never (one false) ≡ 0)
zero-weight = refl , refl , refl , refl

------------------------------------------------------------------------
-- 6. REFUSED: a name of the other class, one class named twice, and a name that the conditions decide.

preset : Store 3
preset = ((tt , nothing) , just (true , nothing)) , nothing

refusals : (weighs only-b ((tt , (false , c)) , (false , a)) about-a (one true) ≡ nothing) × (weighs only-b ((tt , (false , a)) , (false , b)) about-a (one true) ≡ nothing)
         × (solve 3 (b is true ∷ []) ≡ just preset) × (fibre-by 3 1 preset (as-row 3 1 only-a) ((tt , (false , b)) , (false , c)) about-a (one true) ≡ nothing)
refusals = refl , refl , refl , refl

-- Equal weights: the turn makes no difference, and only then (`harmless`).
equal-weights : (weighs only-b by-b ((tt , (4 , 4)) , (5 , 6)) (one true) ≡ just 44) × (unturned-by 3 1 opposite (as-row 3 1 only-b) ((tt , (4 , 4)) , (5 , 6)) (one true) ≡ 44)
equal-weights = refl , refl
