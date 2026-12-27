{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29P, why the replacement is right: for all numbers the builtin says what `_is_`
-- says, and a comparison that does so can take its place in the whole of `recognise`.
module CA29P.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import CA13D.Arithmetic using (choose)
open import CA24H.Even using (Paid; none; ends; whole; paid; listed; pairs; zeros)
open import CA27L.Insert using (_is_; same-rows; if-zeros; recognise)
open import CA27L.Right using (Occurs; slice; recognised; all-recognised)
open import CA28T.Accept using (equal)
open import CA29P.Recognise

Agrees : (Nat → Nat → Bool) → Set
Agrees same? = (m n : Nat) → same? m n ≡ (m is n)

builtin-agrees : Agrees _==_
builtin-agrees zero    zero    = refl
builtin-agrees zero    (suc n) = refl
builtin-agrees (suc m) zero    = refl
builtin-agrees (suc m) (suc n) = builtin-agrees m n

-- CA28T's two tests for one number being at most the other do it as well.
double-agrees : Agrees equal
double-agrees zero    zero    = refl
double-agrees zero    (suc n) = refl
double-agrees (suc m) zero    = refl
double-agrees (suc m) (suc n) = double-agrees m n

module _ (same? : Nat → Nat → Bool) (agrees : Agrees same?) where
  private module W = With same?

  rows-same : (vs ws : List (Nat × Nat)) → W.rows? vs ws ≡ same-rows vs ws
  rows-same []             []             = refl
  rows-same []             (_ ∷ _)        = refl
  rows-same (_ ∷ _)        []             = refl
  rows-same ((x , y) ∷ vs) ((u , v) ∷ ws) =
    trans (cong (λ d → choose d (choose (same? y v) (W.rows? vs ws) false) false) (agrees x u))
    (trans (cong (λ d → choose (x is u) (choose d (W.rows? vs ws) false) false) (agrees y v))
           (cong (λ d → choose (x is u) (choose (y is v) d false) false) (rows-same vs ws)))

  private
    ends-same : (t b c : Nat) (vs : List (Nat × Nat)) → W.if-ends t b c vs ≡ if-zeros t b c vs
    ends-same zero    b c vs = refl
    ends-same (suc r) b c vs = cong (λ d → choose d (just ends) nothing) (rows-same vs (zeros (suc r) b c))

  -- On every list, right or forged
  which-same : (t b c : Nat) (vs : List (Nat × Nat)) → W.which t b c vs ≡ recognise t b c vs
  which-same t b c vs =
    trans (cong (λ d → choose d (just none) (choose (W.rows? vs (pairs t b c)) (just whole) (W.if-ends t b c vs))) (rows-same vs []))
    (trans (cong (λ d → choose (same-rows vs []) (just none) (choose d (just whole) (W.if-ends t b c vs))) (rows-same vs (pairs t b c)))
           (cong (λ r → choose (same-rows vs []) (just none) (choose (same-rows vs (pairs t b c)) (just whole) r)) (ends-same t b c vs)))

------------------------------------------------------------------------
-- So CA27L's theorems hold for the replacement.

which-right : (t b c : Nat) (vs : List (Nat × Nat)) → which t b c vs ≡ recognise t b c vs
which-right = which-same _==_ builtin-agrees

-- What it names is that slice.
named : (t b c : Nat) (vs : List (Nat × Nat)) (p : Paid) → which t b c vs ≡ just p → (vs ≡ listed p t b c) × Occurs p t
named t b c vs p e = recognised t b c vs p (trans (sym (which-right t b c vs)) e)

-- Every slice of the generated search has its name.
every-slice : (t b c f : Nat) → Σ Paid λ p → which t b c (slice t b c f) ≡ just p
every-slice t b c f with all-recognised t b c f
... | p , e = p , trans (which-right t b c (slice t b c f)) e
