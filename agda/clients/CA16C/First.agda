{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16C, a run that stops at its first answer. Its footprint is enough for that
-- answer, and not for the whole result (Controls.one-answer-is-not-all).
module CA16C.First where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA13I.Replay using (Trace; trace)
open import CA16C.Footprint
open import CA16C.Reuse using (matches-left; matches-right)

private variable
  A : Set

Peek : Set → Set
Peek A = Maybe (Trace A) × List Need

-- The right side is walked only if the left one has no answer.
or-right : Peek A → Peek A → Peek A
or-right (just v , xs)  q = just v , xs
or-right (nothing , xs) q = fst q , xs ++ snd q

asking : Need → Peek A → Peek A
asking x p = fst p , x ∷ snd p

peek   : Nat → Decisions → Decisions → Tree A → Peek A
peek-h : Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Peek A
peek-i : Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Peek A
peek n Δ δ (ret v)        = just (trace v Δ n) , []
peek n Δ δ (choice i l r) = peek-h (decided i Δ) n Δ δ i l r
peek n Δ δ fail           = nothing , []
peek-h (just false) n Δ δ i l r = peek n Δ δ l
peek-h (just true)  n Δ δ i l r = peek n Δ δ r
peek-h nothing      n Δ δ i l r = shareᴸ (decided i δ) λ d → asking (i , d) (peek-i d n Δ δ i l r)
peek-i (just false) n       Δ δ i l r = peek n Δ δ l
peek-i (just true)  n       Δ δ i l r = peek n Δ δ r
peek-i nothing      zero    Δ δ i l r = nothing , []
peek-i nothing      (suc n) Δ δ i l r = or-right (peek n ((i , false) ∷ Δ) δ l) (peek n ((i , true) ∷ Δ) δ r)

same-peek   : (n : Nat) (Δ : Decisions) (t : Tree A) (δ ε : Decisions) → Matches (snd (peek n Δ δ t)) ε → peek n Δ ε t ≡ peek n Δ δ t
same-peek-h : (h : Maybe Bool) (n : Nat) (Δ : Decisions) (i : ID) (l r : Tree A) (δ ε : Decisions)
            → Matches (snd (peek-h h n Δ δ i l r)) ε → peek-h h n Δ ε i l r ≡ peek-h h n Δ δ i l r
same-peek-i : (d : Maybe Bool) (n : Nat) (Δ : Decisions) (i : ID) (l r : Tree A) (δ ε : Decisions)
            → Matches (snd (peek-i d n Δ δ i l r)) ε → peek-i d n Δ ε i l r ≡ peek-i d n Δ δ i l r
same-peek n Δ (ret _)        δ ε m = refl
same-peek n Δ (choice i l r) δ ε m = same-peek-h (decided i Δ) n Δ i l r δ ε m
same-peek n Δ fail           δ ε m = refl
same-peek-h (just false) n Δ i l r δ ε m       = same-peek n Δ l δ ε m
same-peek-h (just true)  n Δ i l r δ ε m       = same-peek n Δ r δ ε m
same-peek-h nothing      n Δ i l r δ ε (e , m) = trans
  (cong (λ d → asking (i , d) (peek-i d n Δ ε i l r)) e)
  (cong (asking (i , decided i δ)) (same-peek-i (decided i δ) n Δ i l r δ ε m))
same-peek-i (just false) n       Δ i l r δ ε m = same-peek n Δ l δ ε m
same-peek-i (just true)  n       Δ i l r δ ε m = same-peek n Δ r δ ε m
same-peek-i nothing      zero    Δ i l r δ ε m = refl
same-peek-i {A} nothing  (suc n) Δ i l r δ ε m =
  go (peek n _ δ l) (peek n _ δ r) (peek n _ ε l) (peek n _ ε r) (same-peek n _ l δ ε) (same-peek n _ r δ ε) m
  where
  go : (p q p′ q′ : Peek A) → (Matches (snd p) ε → p′ ≡ p) → (Matches (snd q) ε → q′ ≡ q)
     → Matches (snd (or-right p q)) ε → or-right p′ q′ ≡ or-right p q
  go (just v , xs)  q p′ q′ f g m = trans (cong (λ p → or-right p q′) (f m)) refl
  go (nothing , xs) q p′ q′ f g m = trans (cong (λ p → or-right p q′) (f (matches-left xs (snd q) m)))
                                          (cong (or-right (nothing , xs)) (g (matches-right xs (snd q) m)))

-- It is the first answer of the whole run.
first : List A → Maybe A
first []      = nothing
first (x ∷ _) = just x

private
  first-++ : (p q : Peek A) (xs ys : List (Trace A)) → fst p ≡ first xs → fst q ≡ first ys → fst (or-right p q) ≡ first (xs ++ ys)
  first-++ (just _ , _)  q []       ys () f
  first-++ (just _ , _)  q (x ∷ xs) ys e  f = e
  first-++ (nothing , _) q []       ys e  f = f
  first-++ (nothing , _) q (x ∷ xs) ys () f

peek-first   : (n : Nat) (Δ δ : Decisions) (t : Tree A) → fst (peek n Δ δ t) ≡ first (answers (traces (walk n Δ δ t)))
peek-first-h : (h : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A) → fst (peek-h h n Δ δ i l r) ≡ first (answers (traces (at-home h n Δ δ i l r)))
peek-first-i : (d : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A) → fst (peek-i d n Δ δ i l r) ≡ first (answers (traces (incoming d n Δ δ i l r)))
peek-first n Δ δ (ret _)        = refl
peek-first n Δ δ (choice i l r) = peek-first-h (decided i Δ) n Δ δ i l r
peek-first n Δ δ fail           = refl
peek-first-h (just false) n Δ δ i l r = peek-first n Δ δ l
peek-first-h (just true)  n Δ δ i l r = peek-first n Δ δ r
peek-first-h nothing      n Δ δ i l r = peek-first-i (decided i δ) n Δ δ i l r
peek-first-i (just false) n       Δ δ i l r = peek-first n Δ δ l
peek-first-i (just true)  n       Δ δ i l r = peek-first n Δ δ r
peek-first-i nothing      zero    Δ δ i l r = refl
peek-first-i nothing      (suc n) Δ δ i l r =
  first-++ (peek n _ δ l) (peek n _ δ r) (answers (traces (walk n _ δ l))) _ (peek-first n _ δ l) (peek-first n _ δ r)
