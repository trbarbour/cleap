{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15C: a solver that may stop. It keeps what it was told, and `check` works off
-- at most `k` constraints. All laws hold, since what is owed belongs to the store. It
-- isn't complete.
module CA15C.Owing where

open import Kics.Base
open import CA13H.Language
open import CA13H.Store using (In; start; start-all; tell-all; tell-all-exact; Exact; model; model-in) renaming (Store to Aged)
open import CA13H.Query using (Progress; solved; contradictory; stopped; run; run-says; Says; hide; hide-exact)
open import CA15C.Signature
open import CA15C.Booleans

private
  -- The same constraint in the larger context
  later : (n : Nat) → Atom n → Atom (suc n)
  later n (x is b) = inr x is b
  later n (x ≐ y)  = inr x ≐ inr y
  later n (x ≢ y)  = inr x ≢ inr y

  later-law : (n : Nat) (c : Atom n) (ω : Val (suc n)) → Sat (suc n) ω (later n c) ⇔ Sat n (fst ω) c
  later-law n (x is b) ω = (λ s → s) , λ s → s
  later-law n (x ≐ y)  ω = (λ s → s) , λ s → s
  later-law n (x ≢ y)  ω = (λ s → s) , λ s → s

  all-later : (n : Nat) → Problem n → Problem (suc n)
  all-later n []       = []
  all-later n (c ∷ cs) = later n c ∷ all-later n cs

  all-later-law : (n : Nat) (cs : Problem n) (ω : Val (suc n)) → All (suc n) ω (all-later n cs) ⇔ All n (fst ω) cs
  all-later-law n []       ω = (λ a → a) , λ a → a
  all-later-law n (c ∷ cs) ω = let f , g = later-law n c ω ; f′ , g′ = all-later-law n cs ω in
    (λ { (s , a) → f s , f′ a }) , λ { (s , a) → g s , g′ a }

  last-law : (n : Nat) (cs : Problem n) (c : Atom n) (ρ : Val n) → All n ρ (cs ++ (c ∷ [])) ⇔ (All n ρ cs × Sat n ρ c)
  last-law n []       c ρ = (λ { (s , _) → tt , s }) , λ { (_ , s) → s , tt }
  last-law n (d ∷ cs) c ρ = let f , g = last-law n cs c ρ in
    (λ { (s , a) → let b , t = f a in (s , b) , t }) , λ { ((s , b) , t) → s , g (b , t) }

-- What is worked off, or a contradiction found when hiding, and what is owed
Debt : Nat → Set
Debt n = Maybe (Aged n) × Problem n

Owes : (n : Nat) → Val n → Debt n → Set
Owes n ρ (nothing , cs) = ⊥
Owes n ρ (just σ  , cs) = In n ρ σ × All n ρ cs

private
  told : (n : Nat) → Debt n → Atom n → Debt n
  told n (σ , cs) c = σ , cs ++ (c ∷ [])

  told-law : (n : Nat) (δ : Debt n) (c : Atom n) (ρ : Val n) → Owes n ρ (told n δ c) ⇔ (Owes n ρ δ × Sat n ρ c)
  told-law n (nothing , cs) c ρ = (λ ()) , λ ()
  told-law n (just σ  , cs) c ρ = let f , g = last-law n cs c ρ in
    (λ { (i , a) → let b , s = f a in (i , b) , s }) , λ { ((i , b) , s) → i , g (b , s) }

  opened : (n : Nat) → Debt n → Debt (suc n)
  opened n (nothing , cs) = nothing , []
  opened n (just σ  , cs) = just (σ , nothing) , all-later n cs

  opened-law : (n : Nat) (δ : Debt n) (ω : Val (suc n)) → Owes (suc n) ω (opened n δ) ⇔ Owes n (fst ω) δ
  opened-law n (nothing , cs) ω = (λ ()) , λ ()
  opened-law n (just σ  , cs) ω = let f , g = all-later-law n cs ω in
    (λ { ((i , _) , a) → i , f a }) , λ { (i , a) → (i , tt) , g a }

  -- An unknown can't be dropped while a constraint on it is owed. So hiding works off
  -- all of them, whatever the budget.
  dropped : (n : Nat) → Maybe (Aged (suc n)) → Debt n
  dropped n nothing  = nothing , []
  dropped n (just σ) = just (hide 1 n σ) , []

  closed : (n : Nat) → Debt (suc n) → Debt n
  closed n (nothing , cs) = nothing , []
  closed n (just σ  , cs) = dropped n (tell-all (suc n) σ cs)

  closed-law : (n : Nat) (δ : Debt (suc n)) (ρ : Val n) → Owes n ρ (closed n δ) ⇔ Above Atoms n (λ ω → Owes (suc n) ω δ) ρ
  closed-law n (nothing , cs) ρ = (λ ()) , λ ()
  closed-law n (just σ  , cs) ρ = by (tell-all (suc n) σ cs) (tell-all-exact (suc n) σ cs)
    where
    by : (r : Maybe (Aged (suc n))) → Exact (suc n) r (λ ω → In (suc n) ω σ × All (suc n) ω cs) → Owes n ρ (dropped n r) ⇔ Above Atoms n (λ ω → Owes (suc n) ω (just σ , cs)) ρ
    by nothing  e = (λ ()) , λ { (ω , o , _) → e ω o }
    by (just τ) e = let f , g = hide-exact 1 n τ ρ in
      (λ { (i , _) → let ω , j , h = f i in ω , fst (e ω) j , h }) , λ { (ω , o , h) → g (ω , snd (e ω) o , h) , tt }

  report : (n : Nat) {P : Val n → Set} (r : Progress n) → Says n r P → Verdict P
  report n (solved τ)    s = confirmed (model n τ) (fst (s (model n τ)) (model-in n τ))
  report n contradictory s = refuted s
  report n (stopped _ _) s = undecided

  verdict : Nat → (n : Nat) (δ : Debt n) → Verdict (λ ρ → Owes n ρ δ)
  verdict k n (nothing , cs) = refuted λ ρ ()
  verdict k n (just σ  , cs) = report n (run n k σ cs) (run-says n k σ cs)

-- `check` stops at `k` constraints.
owing : Nat → Domain Atoms
owing k = record
  { Store = Debt ; In = Owes
  ; start = λ n → just (start n) , [] ; tell = told ; fresh = opened ; hide = closed ; check = verdict k
  ; start-in = λ n ρ → start-all n ρ , tt ; tell-law = told-law ; fresh-law = opened-law ; hide-law = closed-law }
