{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38M, still without searches: where all limits are 0, as in each later round, one choice that waits at
-- the end could have been made as one that was made before. Then one subtree is left and not three transitions.
-- So with a first limit of 0 or 1 a gap of three is only there after the very first transition.
module CA38M.Zeros where

open import Kics.Base
open import Kics.Bag using (sym ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Runs
open import CA38M.Shorter using (one-waits)

one-left : Places
one-left = places (0 ∷ []) 0

Zeros : List Nat → Set
Zeros []           = ⊤
Zeros (zero ∷ ns)  = Zeros ns
Zeros (suc _ ∷ ns) = ⊥

private
  zeros-opened : (w : Nat) (ns : List Nat) → Zeros ns → Zeros (opening w ns)
  zeros-opened zero    ns z = z
  zeros-opened (suc w) ns z = zeros-opened w (0 ∷ 0 ∷ ns) z

  -- It was made before. Or none was made in this round, and one more subtree does as well as the one that waits.
  Instead : List Nat → Nat → Trace → Set
  Instead ns w bs = Run (places ns w) bs one-left ⊎ ((w ≡ 1) × Run (places (0 ∷ ns) 0) bs one-left)

  one : {P P′ : Places} (b : Bool) (bs : Trace) → P′ ∈ moves P b → Run P′ bs one-left → Run P (b ∷ bs) one-left
  one {P′ = P′} b bs m r = P′ , (m , r)

  takes : (b : Bool) (ns : List Nat) (w : Nat) → places ns w ∈ moves (places (0 ∷ ns) w) b
  takes true  ns w = inl refl
  takes false ns w = inl refl

instead : (bs : Trace) (ns : List Nat) (w : Nat) → Zeros ns → Run (places ns w) bs one-waits → Instead ns w bs
instead []           ns            w z e = inr (cong Places.wait e , subst (λ ns → places (0 ∷ ns) 0 ≡ one-left) (sym (cong Places.limits e)) refl)
instead (b ∷ bs)     []            zero    z (P , (() , r))
instead (true ∷ bs)  []            (suc w) z (P , (() , r))
instead (false ∷ bs) []            (suc w) z (P , (inr () , r))
instead (false ∷ bs) []            (suc w) z (P , (inl refl , r)) = by (instead bs (opening w (0 ∷ 0 ∷ [])) zero (zeros-opened w (0 ∷ 0 ∷ []) tt) r)
  where
  by : Instead (opening w (0 ∷ 0 ∷ [])) zero bs → Instead [] (suc w) (false ∷ bs)
  by (inl q) = inl (one {places [] (suc w)} false bs (inl refl) q)
  by (inr (() , _))
instead (b ∷ bs)     (suc _ ∷ ns)  w () r
instead (true ∷ bs)  (zero ∷ ns)   w z (P , (inr () , r))
instead (true ∷ bs)  (zero ∷ ns)   w z (P , (inl refl , r)) = by (instead bs ns w z r)
  where
  by : Instead ns w bs → Instead (0 ∷ ns) w (true ∷ bs)
  by (inl q)       = inl (one {places (0 ∷ ns) w} true bs (takes true ns w) q)
  by (inr (e , q)) = inr (e , one {places (0 ∷ 0 ∷ ns) 0} true bs (takes true (0 ∷ ns) 0) q)
instead (false ∷ bs) (zero ∷ ns)   w z (P , (inl refl , r)) = by (instead bs ns w z r)
  where
  by : Instead ns w bs → Instead (0 ∷ ns) w (false ∷ bs)
  by (inl q)       = inl (one {places (0 ∷ ns) w} false bs (takes false ns w) q)
  by (inr (e , q)) = inr (e , one {places (0 ∷ 0 ∷ ns) 0} false bs (takes false (0 ∷ ns) 0) q)
instead (false ∷ bs) (zero ∷ ns)   w z (P , (inr (inl refl) , r)) = by (instead bs (0 ∷ ns) w z r)
  where
  by : Instead (0 ∷ ns) w bs → Instead (0 ∷ ns) w (false ∷ bs)
  by (inl q)       = inl (one {places (0 ∷ ns) w} false bs (inr (inl refl)) q)
  by (inr (e , q)) = inr (e , one {places (0 ∷ 0 ∷ ns) 0} false bs (inr (inl refl)) q)
instead (false ∷ bs) (zero ∷ ns)   w z (P , (inr (inr (inl refl)) , r)) = by (instead bs ns (suc w) z r)
  where
  pred : Nat → Nat
  pred zero    = zero
  pred (suc n) = n
  by : Instead ns (suc w) bs → Instead (0 ∷ ns) w (false ∷ bs)
  by (inl q)       = inl (one {places (0 ∷ ns) w} false bs (inr (inr (inl refl))) q)
  by (inr (e , q)) = inl (subst (λ w → Run (places (0 ∷ ns) w) (false ∷ bs) one-left) (sym (cong pred e)) (one {places (0 ∷ ns) 0} false bs (inr (inl refl)) q))
instead (false ∷ bs) (zero ∷ ns)   w z (P , (inr (inr (inr ())) , r))

private
  from-round : (bs : Trace) (ns : List Nat) → Zeros ns → Run (places ns zero) bs one-waits → Run (places ns zero) bs one-left
  from-round bs ns z r = by (instead bs ns zero z r)
    where
    by : Instead ns zero bs → Run (places ns zero) bs one-left
    by (inl q)        = q
    by (inr (() , _))

small-first : (first : Nat) → first ≤ 1 → (b c : Bool) (bs : Trace) → one-waits ∈ reached first b (c ∷ bs) → one-left ∈ reached first b (c ∷ bs)
small-first first s b c bs i = by (only-reached first b (c ∷ bs) one-waits i)
  where
  on : (first : Nat) → first ≤ 1 → (b c : Bool) (P : Places) → P ∈ first-moves first b → Run P (c ∷ bs) one-waits → Run P (c ∷ bs) one-left
  on first      s true  c P (inl refl)       (_ , (() , _))
  on first      s true  c P (inr ())         r
  on zero       s false c P (inl refl)       (_ , (() , _))
  on zero       s false true  P (inr (inl refl)) (_ , (() , _))
  on zero       s false false P (inr (inl refl)) (_ , (inl refl , r)) = places (0 ∷ 0 ∷ []) 0 , (inl refl , from-round bs (0 ∷ 0 ∷ []) tt r)
  on zero       s false false P (inr (inl refl)) (_ , (inr () , r))
  on zero       s false c P (inr (inr ()))   r
  on (suc zero) s false c P (inl refl)       (_ , (() , _))
  on (suc zero) s false c P (inr (inl refl)) r = from-round (c ∷ bs) (0 ∷ 0 ∷ []) tt r
  on (suc zero) s false c P (inr (inr ()))   r
  on (suc (suc n)) () b c P m r
  by : (Σ Places λ P → (P ∈ first-moves first b) × Run P (c ∷ bs) one-waits) → one-left ∈ reached first b (c ∷ bs)
  by (P , (m , r)) = reached-if first b (c ∷ bs) P one-left m (on first s b c P m r)
