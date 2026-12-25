{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15C: a solver that keeps a table of the valuations still possible. It works
-- for any decidable constraints on bits, and shares only their meaning with the store
-- of CA13H. It tries `true` first, so its witnesses are its own.
open import Kics.Base
open import Kics.Bag using (Dec)
open import CA13H.Language using (Val)

module CA15C.Table (Con : Nat → Set) (Sat : (n : Nat) → Val n → Con n → Set)
                   (sat? : (n : Nat) (ρ : Val n) (c : Con n) → Dec (Sat n ρ c)) where

open import Kics.Bag using (yes; no; subst; sym; trans; cong)
open import CA13H.Language using (_⇔_)
open import CA15C.Signature
open import CA15C.Booleans using (bits)

Rows : Nat → Set
Rows n = List (Val n)

------------------------------------------------------------------------
-- The operations

put : {A P : Set} → Dec P → A → List A → List A
put (yes _) x xs = x ∷ xs
put (no _)  x xs = xs

pass : (n : Nat) → Con n → Rows n → Rows n
pass n c []       = []
pass n c (ρ ∷ xs) = put (sat? n ρ c) ρ (pass n c xs)

longer : (n : Nat) → Rows n → Rows (suc n)
longer n []       = []
longer n (ρ ∷ xs) = (ρ , true) ∷ (ρ , false) ∷ longer n xs

-- A row stays for each row that had it, so the same one can come twice.
shorter : (n : Nat) → Rows (suc n) → Rows n
shorter n []       = []
shorter n (ω ∷ xs) = fst ω ∷ shorter n xs

all : (n : Nat) → Rows n
all zero    = tt ∷ []
all (suc n) = longer n (all n)

------------------------------------------------------------------------
-- Their laws

private
  pass-law : (n : Nat) (xs : Rows n) (c : Con n) (ρ : Val n) → (ρ ∈ pass n c xs) ⇔ ((ρ ∈ xs) × Sat n ρ c)
  pass-law n []       c ρ = (λ ()) , λ ()
  pass-law n (x ∷ xs) c ρ = at (sat? n x c)
    where
    f = fst (pass-law n xs c ρ)
    g = snd (pass-law n xs c ρ)
    at : (d : Dec (Sat n x c)) → (ρ ∈ put d x (pass n c xs)) ⇔ ((ρ ∈ (x ∷ xs)) × Sat n ρ c)
    at (yes s) = (λ { (inl e) → inl e , subst (λ ρ → Sat n ρ c) e s ; (inr m) → let i , t = f m in inr i , t })
               , λ { (inl e , _) → inl e ; (inr i , t) → inr (g (i , t)) }
    at (no k)  = (λ m → let i , t = f m in inr i , t)
               , λ { (inl e , t) → ⊥-elim (k (subst (λ ρ → Sat n ρ c) (sym e) t)) ; (inr i , t) → g (i , t) }

  longer-law : (n : Nat) (xs : Rows n) (ω : Val (suc n)) → (ω ∈ longer n xs) ⇔ (fst ω ∈ xs)
  longer-law n []       ω = (λ ()) , λ ()
  longer-law n (x ∷ xs) (ρ , b) = (λ { (inl e) → inl (cong fst e) ; (inr (inl e)) → inl (cong fst e) ; (inr (inr m)) → inr (fst (longer-law n xs (ρ , b)) m) })
                                , λ { (inl e) → head b e ; (inr m) → inr (inr (snd (longer-law n xs (ρ , b)) m)) }
    where
    head : (b : Bool) → x ≡ ρ → (ρ , b) ∈ longer n (x ∷ xs)
    head true  e = inl (cong (_, true) e)
    head false e = inr (inl (cong (_, false) e))

  shorter-law : (n : Nat) (xs : Rows (suc n)) (ρ : Val n) → (ρ ∈ shorter n xs) ⇔ Σ (Val (suc n)) λ ω → (ω ∈ xs) × (fst ω ≡ ρ)
  shorter-law n []       ρ = (λ ()) , λ ()
  shorter-law n (x ∷ xs) ρ = let f , g = shorter-law n xs ρ in
    (λ { (inl e) → x , inl refl , e ; (inr m) → let ω , i , e = f m in ω , inr i , e }) ,
    λ { (ω , inl e , h) → inl (trans (cong fst e) h) ; (ω , inr i , h) → inr (g (ω , i , h)) }

  all-in : (n : Nat) (ρ : Val n) → ρ ∈ all n
  all-in zero    ρ = inl refl
  all-in (suc n) ω = snd (longer-law n (all n) ω) (all-in n (fst ω))

-- The first row is the witness, and an empty table the refutation.
first : (n : Nat) (xs : Rows n) → Verdict (λ ρ → ρ ∈ xs)
first n []       = refuted λ ρ ()
first n (ρ ∷ xs) = confirmed ρ (inl refl)

table : Domain (bits Con Sat)
table = record
  { Store = Rows ; In = λ n ρ xs → ρ ∈ xs
  ; start = all ; tell = λ n xs c → pass n c xs ; fresh = longer ; hide = shorter ; check = first
  ; start-in = all-in ; tell-law = pass-law ; fresh-law = longer-law ; hide-law = shorter-law }

------------------------------------------------------------------------
-- The extras

table-complete : Complete (bits Con Sat) table
table-complete n []       = tt
table-complete n (_ ∷ _) = tt

table-lists : Listing (bits Con Sat) table
table-lists n xs = xs , λ ρ → (λ m → m) , λ m → m

table-entails : Entailing (bits Con Sat) table
table-entails n []       c = yes λ ρ ()
table-entails n (x ∷ xs) c = both (sat? n x c) (table-entails n xs c)
  where
  both : Dec (Sat n x c) → Dec ((ρ : Val n) → ρ ∈ xs → Sat n ρ c) → Dec ((ρ : Val n) → ρ ∈ (x ∷ xs) → Sat n ρ c)
  both (yes s) (yes h) = yes λ { ρ (inl e) → subst (λ ρ → Sat n ρ c) e s ; ρ (inr m) → h ρ m }
  both (yes s) (no k)  = no λ h → k λ ρ m → h ρ (inr m)
  both (no k)  _       = no λ h → k (h x (inl refl))
