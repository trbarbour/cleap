{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23G, closed cases with results written by hand, and three readers that are wrong
-- or make every row. Proofs find the first two. The third gives the right answers.
module CA23G.Controls where

open import Kics.Base
open import Kics.Bag using (cong ; trans)
open import Kics.Runtime
open import CA13H.Language using (Val)
open import CA13H.Store using (Store ; Form ; val)
open import CA14C.Program
open import CA14C.Contract using (≤-or-more)
open import CA15A.Solve using (store)
open import CA18D.Word using (need)
open import CA19B.Told
open import CA19B.Plan
open import CA19B.Controls using (a ; b ; c ; contrary ; refuse ; sevens)
open import CA23G.Cursor
open import CA23G.Reader
open import CA23G.Cost
open import CA23G.Right

-- Different keys: true, false behind it, and so on
key-no : Nat → ID
key-no zero    = false ∷ []
key-no (suc n) = true ∷ key-no n

keys-from : (k n : Nat) → Keys n
keys-from k zero    = tt
keys-from k (suc n) = key-no k , keys-from (suc k) n

wide : (n : Nat) → Guards n → Plan (Bits n)
wide n gs = block n (keys-from 0 n) gs λ ρ → ρ

all-true : (n : Nat) → Guards n
all-true zero    = []
all-true (suc n) = var (inl tt) ≐ bit true ∷ map later (all-true n)

------------------------------------------------------------------------
-- 1. Zero, one, two and all of four rows, and a request beyond the end

four : (read 2 [] (wide 2 []) 0 ≡ [])
     × (read 2 [] (wide 2 []) 1 ≡ (false , false , tt) ∷ [])
     × (read 2 [] (wide 2 []) 2 ≡ (false , false , tt) ∷ (false , true , tt) ∷ [])
     × (read 2 [] (wide 2 []) 9 ≡ (false , false , tt) ∷ (false , true , tt) ∷ (true , false , tt) ∷ (true , true , tt) ∷ [])
     × (ends 2 [] (wide 2 []) ≡ exhausted)
four = refl , refl , refl , refl , refl

-- The only solution is the last of the rows. It comes first here.
late : (read 3 [] (wide 3 (all-true 3)) 1 ≡ (true , true , true , tt) ∷ []) × (read 3 [] (wide 3 (all-true 3)) 2 ≡ (true , true , true , tt) ∷ [])
late = refl , refl

-- One key twice, and a key that was decided before
repeated : read 1 [] (block 2 (a , a , tt) [] λ ρ → ρ) 9 ≡ (false , false , tt) ∷ (true , true , tt) ∷ []
repeated = refl
before : read 1 ((a , true) ∷ []) (block 2 (a , b , tt) [] λ ρ → ρ) 9 ≡ (true , false , tt) ∷ (true , true , tt) ∷ []
before = refl

-- Conditional draws: the early branch is read before the late one is priced.
sevens-read : (read 1 [] (sevens a b) 9 ≡ 7 ∷ []) × (ends 1 [] (sevens a b) ≡ cut)
            × (read 2 [] (sevens a b) 2 ≡ 7 ∷ 7 ∷ []) × (ends 2 [] (sevens a b) ≡ exhausted)
sevens-read = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. The price comes first. The conditions can't hold, and the draw isn't paid.

unpaid : (read 0 [] (block 1 (a , tt) contrary λ ρ → ρ) 1 ≡ []) × (ends 0 [] (block 1 (a , tt) contrary λ ρ → ρ) ≡ cut)
       × (search 0 [] (tree (block 1 (a , tt) contrary λ ρ → ρ)) ≡ outcome [] cut)
unpaid = refl , refl , refl

-- A reader that asks the solver first, and says that nothing is left if it finds nothing
solver-first : {A : Set} → Nat → Decisions → Plan A → Status
solver-first {A} f δ p = go (branches p)
  where
  go : List (Branch A) → Status
  by : (β : Branch A) → Entry → Status
  if : {n : Nat} → Maybe (Store n) → Status → Status
  charge-of : {P Q : Set} → P ⊎ Q → Status
  go []       = exhausted
  go (β ∷ βs) = both (by β (enter δ (route β))) (go βs)
  by β nothing        = exhausted
  by β (just (t , ε)) = if (store (width β) (told (width β) ε (keys β) ++ guards β)) (charge-of (≤-or-more (t + need (width β) ε (keys β)) f))
  charge-of (inl _) = exhausted
  charge-of (inr _) = cut
  if nothing  s = exhausted
  if (just _) s = s

solver-first-wrong : solver-first 0 [] (block 1 (a , tt) contrary λ ρ → ρ) ≡ exhausted
solver-first-wrong = refl

------------------------------------------------------------------------
-- 3. The count of the solver's steps, for a block without a solution

contradicted : (solver-dives 1 contrary ≡ 3) × (store 1 contrary ≡ nothing)
contradicted = refl , refl

------------------------------------------------------------------------
-- 4. Reversed: an open unknown starts with `true`.

last-in : (n : Nat) → Store n → Val n
last-in zero    σ             = tt
last-in (suc n) (σ , nothing) = last-in n σ , true
last-in (suc n) (σ , just f)  = last-in n σ , val n (last-in n σ) f

-- And a list that is turned round twice, which is the same list with every row made
turned : {A : Set} → List A → List A → List A
turned ys []       = ys
turned ys (x ∷ xs) = turned (x ∷ ys) xs

twice-turned : {A : Set} → List A → List A
twice-turned xs = turned [] (turned [] xs)

private
  back : {A : Set} (ys zs xs : List A) → turned zs (turned ys xs) ≡ turned (xs ++ zs) ys
  back ys zs []       = refl
  back ys zs (x ∷ xs) = back (x ∷ ys) zs xs

  ++-[] : {A : Set} (xs : List A) → (xs ++ []) ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

nobody-sees : {A : Set} (q : Nat) (xs : List A) → firsts q (twice-turned xs) ≡ firsts q xs
nobody-sees q xs = cong (firsts q) (trans (back [] [] xs) (++-[] xs))
