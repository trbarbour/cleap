{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15C: the store of CA13H as a solver. A contradiction, which that store can't
-- hold, is the absence of a store. The laws are CA13H's theorems.
module CA15C.Aged where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import CA13H.Language
open import CA13H.Store using (In; Form; val; Defined; Exact; start; start-all; tell; tell-exact; model; model-in) renaming (Store to Aged)
open import CA13H.Query using (hide; hide-exact)
open import CA13H.Enumerate using (listed; extend; models; listed-count; count)
open import CA15C.Signature
open import CA15C.Booleans
open import CA15C.Finite

------------------------------------------------------------------------
-- The solver

Held : (n : Nat) → Val n → Maybe (Aged n) → Set
Held n ρ nothing  = ⊥
Held n ρ (just σ) = In n ρ σ

private
  told : (n : Nat) → Maybe (Aged n) → Atom n → Maybe (Aged n)
  told n nothing  c = nothing
  told n (just σ) c = tell n σ c

  opened : (n : Nat) → Maybe (Aged n) → Maybe (Aged (suc n))
  opened n nothing  = nothing
  opened n (just σ) = just (σ , nothing)

  closed : (n : Nat) → Maybe (Aged (suc n)) → Maybe (Aged n)
  closed n nothing  = nothing
  closed n (just σ) = just (hide 1 n σ)

  verdict : (n : Nat) (σ : Maybe (Aged n)) → Verdict (λ ρ → Held n ρ σ)
  verdict n nothing  = refuted λ ρ ()
  verdict n (just σ) = confirmed (model n σ) (model-in n σ)

  exact-held : (n : Nat) (r : Maybe (Aged n)) {P : Val n → Set} → Exact n r P → (ρ : Val n) → Held n ρ r ⇔ P ρ
  exact-held n nothing  e ρ = (λ ()) , e ρ
  exact-held n (just σ) e ρ = e ρ

  told-law : (n : Nat) (σ : Maybe (Aged n)) (c : Atom n) (ρ : Val n) → Held n ρ (told n σ c) ⇔ (Held n ρ σ × Sat n ρ c)
  told-law n nothing  c ρ = (λ ()) , λ ()
  told-law n (just σ) c ρ = exact-held n (tell n σ c) (tell-exact n σ c) ρ

  opened-law : (n : Nat) (σ : Maybe (Aged n)) (ω : Val (suc n)) → Held (suc n) ω (opened n σ) ⇔ Held n (fst ω) σ
  opened-law n nothing  ω = (λ ()) , λ ()
  opened-law n (just σ) ω = fst , λ m → m , tt

  closed-law : (n : Nat) (σ : Maybe (Aged (suc n))) (ρ : Val n) → Held n ρ (closed n σ) ⇔ Σ (Val (suc n)) λ ω → Held (suc n) ω σ × (fst ω ≡ ρ)
  closed-law n nothing  ρ = (λ ()) , λ ()
  closed-law n (just σ) ρ = hide-exact 1 n σ ρ

aged : Domain Atoms
aged = record
  { Store = λ n → Maybe (Aged n) ; In = Held
  ; start = λ n → just (start n) ; tell = told ; fresh = opened ; hide = closed ; check = verdict
  ; start-in = start-all ; tell-law = told-law ; fresh-law = opened-law ; hide-law = closed-law }

------------------------------------------------------------------------
-- The extras

aged-complete : Complete Atoms aged
aged-complete n nothing  = tt
aged-complete n (just _) = tt

aged-entails : Entailing Atoms aged
aged-entails = entailing Atoms aged complement aged-complete

private
  -- Where a valuation of the larger context comes from in the list
  below : (n : Nat) (d : Maybe (Form n)) (xs : List (Val n)) (ω : Val (suc n)) → ω ∈ each xs (extend n d) → fst ω ∈ xs
  below n nothing  (x ∷ xs) ω (inl e)       = inl (cong fst e)
  below n nothing  (x ∷ xs) ω (inr (inl e)) = inl (cong fst e)
  below n nothing  (x ∷ xs) ω (inr (inr m)) = inr (below n nothing xs ω m)
  below n (just f) (x ∷ xs) ω (inl e)       = inl (cong fst e)
  below n (just f) (x ∷ xs) ω (inr m)       = inr (below n (just f) xs ω m)

  above-defined : (n : Nat) (d : Maybe (Form n)) (xs : List (Val n)) (ρ : Val n) (b : Bool) → (ρ , b) ∈ each xs (extend n d) → Defined n ρ b d
  above-defined n nothing  xs       ρ b m       = tt
  above-defined n (just f) (x ∷ xs) ρ b (inl e) = trans (sym (cong snd′ e)) (cong (λ ω → val n (fst ω) f) e)
    where
    snd′ : Val (suc n) → Bool
    snd′ (_ , c) = c
  above-defined n (just f) (x ∷ xs) ρ b (inr m) = above-defined n (just f) xs ρ b m

  above : (n : Nat) (d : Maybe (Form n)) (xs : List (Val n)) (ρ : Val n) (b : Bool) → ρ ∈ xs → Defined n ρ b d → (ρ , b) ∈ each xs (extend n d)
  above n nothing  (x ∷ xs) ρ false (inl e) h = inl (cong (_, false) e)
  above n nothing  (x ∷ xs) ρ true  (inl e) h = inr (inl (cong (_, true) e))
  above n nothing  (x ∷ xs) ρ b     (inr m) h = inr (inr (above n nothing xs ρ b m h))
  above n (just f) (x ∷ xs) ρ b     (inl e) h = inl (trans (cong (λ x → x , val n x f) e) (cong (ρ ,_) (sym h)))
  above n (just f) (x ∷ xs) ρ b     (inr m) h = inr (above n (just f) xs ρ b m h)

  listed-in : (n : Nat) (σ : Aged n) (ρ : Val n) → (ρ ∈ listed n σ) ⇔ In n ρ σ
  listed-in zero    σ       ρ       = (λ _ → tt) , λ _ → inl refl
  listed-in (suc n) (σ , d) (ρ , b) = let f , g = listed-in n σ ρ in
    (λ m → f (below n d (listed n σ) (ρ , b) m) , above-defined n d (listed n σ) ρ b m) , λ { (i , h) → above n d (listed n σ) ρ b (g i) h }

  apart : (n : Nat) {x : Val n} {ω : Val (suc n)} → (x , false) ≡ ω → (x , true) ≡ ω → ⊥
  apart n refl ()

  each-once : (n : Nat) (d : Maybe (Form n)) (xs : List (Val n)) → Once xs → Once (each xs (extend n d))
  each-once n d        []       o ω ()
  each-once n nothing  (x ∷ xs) o ω p q = at p q
    where
    rest = each-once n nothing xs λ a p q → inr-same (o a (inr p) (inr q))
    -- The first row can't come again.
    never : {A : Set} (e : x ≡ fst ω) → ω ∈ each xs (extend n nothing) → A
    never e m = ⊥-elim (inl≢inr (o (fst ω) (inl e) (inr (below n nothing xs ω m))))
    at : (p q : ω ∈ each (x ∷ xs) (extend n nothing)) → p ≡ q
    at (inl e)       (inl f)       = cong inl (one-proof (suc n) e f)
    at (inl e)       (inr (inl f)) = ⊥-elim (apart n e f)
    at (inl e)       (inr (inr m)) = never (cong fst e) m
    at (inr (inl e)) (inl f)       = ⊥-elim (apart n f e)
    at (inr (inl e)) (inr (inl f)) = cong (λ e → inr (inl e)) (one-proof (suc n) e f)
    at (inr (inl e)) (inr (inr m)) = never (cong fst e) m
    at (inr (inr m)) (inl f)       = never (cong fst f) m
    at (inr (inr m)) (inr (inl f)) = never (cong fst f) m
    at (inr (inr m)) (inr (inr k)) = cong (λ m → inr (inr m)) (rest ω m k)
  each-once n (just f) (x ∷ xs) o ω p q = at p q
    where
    rest = each-once n (just f) xs λ a p q → inr-same (o a (inr p) (inr q))
    never : {A : Set} (e : x ≡ fst ω) → ω ∈ each xs (extend n (just f)) → A
    never e m = ⊥-elim (inl≢inr (o (fst ω) (inl e) (inr (below n (just f) xs ω m))))
    at : (p q : ω ∈ each (x ∷ xs) (extend n (just f))) → p ≡ q
    at (inl e) (inl g) = cong inl (one-proof (suc n) e g)
    at (inl e) (inr m) = never (cong fst e) m
    at (inr m) (inl g) = never (cong fst g) m
    at (inr m) (inr k) = cong inr (rest ω m k)

  listed-once : (n : Nat) (σ : Aged n) → Once (listed n σ)
  listed-once zero    σ       ω = at
    where
    at : (p q : (tt ≡ ω) ⊎ ⊥) → p ≡ q
    at (inl p) (inl q) = cong inl (one-proof zero p q)
    at (inl _) (inr ())
    at (inr ()) _
  listed-once (suc n) (σ , d) = each-once n d (listed n σ) (listed-once n σ)

aged-lists : Listing Atoms aged
aged-lists n nothing  = [] , λ ρ → (λ ()) , λ ()
aged-lists n (just σ) = listed n σ , listed-in n σ

-- The number of members from the open entries alone: no list is made.
aged-counts : Counting Atoms aged
aged-counts n nothing  = zero , none
  where
  none : Counts Atoms aged n nothing zero
  none []       l o = refl
  none (x ∷ xs) l o = ⊥-elim (fst (l x) (inl refl))
aged-counts n (just σ) = models n σ , λ xs l o →
  trans (size-same xs (listed n σ) o (listed-once n σ)
    (λ ρ m → snd (listed-in n σ ρ) (fst (l ρ) m)) λ ρ m → snd (l ρ) (fst (listed-in n σ ρ) m))
  (trans (counted (listed n σ)) (listed-count n σ))
  where
  counted : (xs : List (Val n)) → size xs ≡ count xs
  counted []       = refl
  counted (_ ∷ xs) = cong suc (counted xs)
