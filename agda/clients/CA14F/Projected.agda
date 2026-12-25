{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14F, what is left of a rank when a client shows less of each answer than the payment.
module CA14F.Projected where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (Outcome; outcome; answers; status; _≤_)
open import CA12D.Interval using (Payment)
open import CA12D.Replay using (reference)
open import CA14F.Lists
open import CA14F.Occurrences
open import CA14F.Ranked
open import CA14F.Rank

private variable
  A B : Set

-- The client's view of an answer changes, and its label stays.
seen : (A → B) → Labelled A → Labelled B
seen f (l , a) = l , f a

shown : (Payment → B) → (t b c fuel : Nat) → Outcome (Labelled B)
shown f t b c fuel = mapᴼ (seen f) (labelled t b c fuel)

private
  taken-shown : (f : Payment → B) (t b c fuel r : Nat) → nth (answers (shown f t b c fuel)) r ≡ apply (seen f) (nth (answers (labelled t b c fuel)) r)
  taken-shown f t b c fuel r = nth-map (seen f) (answers (labelled t b c fuel)) r

-- With labels, any view keeps the place of an affordable rank and its label, a constant view too.
shown-at : (f : Payment → B) (t b c fuel r : Nat) → suc r ≤ size t b c → charged t b c r ≤ t + fuel
         → nth (answers (shown f t b c fuel)) r ≡ just (label b c (payment t b r) , f (payment t b r))
shown-at f t b c fuel r p q = trans (taken-shown f t b c fuel r) (cong (apply (seen f)) (filtered t b c fuel r p q))

-- And the label alone gives back the payment that isn't shown.
recovered : (t b c r : Nat) → suc r ≤ size t b c → payment-of b c (label b c (payment t b r)) ≡ payment t b r
recovered t b c r p = let x≤b , y≤c , _ = rank-solves t b c r p in label-tells b c (payment t b r) x≤b y≤c

-- So two ranks with one label are one rank, whatever is shown.
labels-differ : (t b c r r′ : Nat) → suc r ≤ size t b c → suc r′ ≤ size t b c → label b c (payment t b r) ≡ label b c (payment t b r′) → r ≡ r′
labels-differ t b c r r′ p p′ e = +-cancel (lowest t b) (cong snd (trans (sym (recovered t b c r p)) (trans (cong (payment-of b c) e) (recovered t b c r′ p′))))
  where open import CA12D.Numbers using (+-cancel)
        open import CA12D.Interval using (lowest)

------------------------------------------------------------------------
-- Without labels a constant view keeps the number of answers and nothing else

constant : Payment → ⊤
constant _ = tt

bare : List Payment → List ⊤
bare = map constant

long-map : (f : A → B) (xs : List A) → long (map f xs) ≡ long xs
long-map f []       = refl
long-map f (x ∷ xs) = cong suc (long-map f xs)

only-the-number : (xs ys : List Payment) → long xs ≡ long ys → bare xs ≡ bare ys
only-the-number []       []       e = refl
only-the-number []       (_ ∷ _)  ()
only-the-number (_ ∷ _)  []       ()
only-the-number (x ∷ xs) (y ∷ ys) e = cong (tt ∷_) (only-the-number xs ys (cong (λ { zero → zero ; (suc n) → n }) e))

-- All entries look alike, so no function of what is at a rank tells two payments apart.
no-telling : (g : ⊤ → Payment) (v w : Payment) → (v ≡ w → ⊥) → g (constant v) ≡ v → g (constant w) ≡ w → ⊥
no-telling g v w d e e′ = d (trans (sym e) e′)
