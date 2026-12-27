{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30H, the part that runs: rows and routes for many numbers at once. The numbers are
-- divided at each unknown, and numbers that are on the same side share the work for the rest of
-- their way. So do rows on the same side of a draw. Every division keeps the places, and the
-- answers of the two sides are put back there, so the caller's order needs no sorting. A side
-- that nobody asks for is not made. No proof is here.
module CA30H.Batch where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Decisions ; Tree ; ret ; choice ; fail ; decided)
open import CA13H.Language using (Val)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA15A.Translate using (row)
open import CA19B.Plan using (Plan ; tree)
open import CA20C.Assign using (assigned)
open import CA20C.Ends using (End ; won ; lost ; halted ; step)
open import CA22G.Exact using (_!_)
open import CA25F.Select using (Won)
open import CA27P.Merge using (Solved ; Weighed ; weight ; labels ; aside ; going)
open import CA29G.Route using (with-end)

private variable
  A P Q R S X : Set

------------------------------------------------------------------------
-- 1. Answers, one for each question of a list, in its place

Answers : Set → List Q → Set
Answers R []       = ⊤
Answers R (_ ∷ qs) = R × Answers R qs

listed : (qs : List Q) → Answers R qs → List R
listed []       _        = []
listed (_ ∷ qs) (r , as) = r ∷ listed qs as

-- Each question on its own
own : (Q → R) → (qs : List Q) → Answers R qs
own f []       = tt
own f (q ∷ qs) = f q , own f qs

-- The answers to other questions, taken for these
onto : (g : Q → P) (qs : List Q) → Answers R (map g qs) → Answers R qs
onto g []       _        = tt
onto g (q ∷ qs) (r , as) = r , onto g qs as

finish : (Q → R → S) → (qs : List Q) → Answers R qs → Answers S qs
finish g []       _        = tt
finish g (q ∷ qs) (r , as) = g q r , finish g qs as

------------------------------------------------------------------------
-- 2. Questions for two sides

left-in : P ⊎ S → List P → List P
left-in (inl p) ps = p ∷ ps
left-in (inr _) ps = ps

right-in : P ⊎ S → List S → List S
right-in (inl _) ss = ss
right-in (inr s) ss = s ∷ ss

lefts : List (P ⊎ S) → List P
lefts []       = []
lefts (q ∷ qs) = left-in q (lefts qs)

rights : List (P ⊎ S) → List S
rights []       = []
rights (q ∷ qs) = right-in q (rights qs)

-- Each side's answers go back to the places of its questions.
woven  : (qs : List (P ⊎ S)) → Answers R (lefts qs) → Answers R (rights qs) → Answers R qs
placed : (q : P ⊎ S) (qs : List (P ⊎ S)) → Answers R (left-in q (lefts qs)) → Answers R (right-in q (rights qs)) → R × Answers R qs
woven []       _  _  = tt
woven (q ∷ qs) as bs = placed q qs as bs
placed (inl _) qs (r , as) bs       = r , woven qs as bs
placed (inr _) qs as       (r , bs) = r , woven qs as bs

-- A way to answer many questions at once
Batch : Set → Set → Set
Batch Q R = (qs : List Q) → Answers R qs

if-asked : Batch Q R → Batch Q R
if-asked f []       = tt
if-asked f (q ∷ qs) = f (q ∷ qs)

either : Batch P R → Batch S R → Batch (P ⊎ S) R
either f g qs = woven qs (if-asked f (lefts qs)) (if-asked g (rights qs))

divided : (Q → P ⊎ S) → Batch P R → Batch S R → Batch Q R
divided d f g qs = onto d qs (either f g (map d qs))

------------------------------------------------------------------------
-- 3. From numbers to rows, as CA27P's `pick`. At each unknown the rows with `false` are counted
-- once for all numbers that came so far together.

below : Nat → Nat → Nat ⊎ Nat
below s k = on (k < s)
  where
  on : Bool → Nat ⊎ Nat
  on true  = inl k
  on false = inr (k - s)

nobody : Batch Q (Maybe R)
nobody = own λ _ → nothing

-- `next` goes on from the unknowns that are chosen, with the labels of the blocks that are left.
Next : Nat → Set → Set → Set
Next n X R = Val n → List (Weighed X) → Batch Nat (Maybe R)

picks  : (n : Nat) → List (Solved n (Weighed X)) → Next n X R → Batch Nat (Maybe R)
halved : (n : Nat) → Val n → (low high : List (Weighed X)) → Next (suc n) X R → Batch Nat (Maybe R)
picks zero    bs next = divided (below (weight (labels bs))) (next tt (labels bs)) nobody
picks (suc n) bs next = picks n (map aside bs) λ θ xs → halved n θ (going n θ false xs) (going n θ true xs) next
halved n θ low high next = divided (below (weight low)) (next (θ , false) low) (next (θ , true) high)

named : {m : Nat} → Bits m → Maybe (Weighed X) → Maybe (Bits m × X)
named ρ nothing        = nothing
named ρ (just (_ , x)) = just (ρ , x)

-- The row is made once for all numbers that mean it.
at-row : {m : Nat} → Bits m → List (Weighed X) → Batch Nat (Maybe (Bits m × X))
at-row ρ xs = own λ k → named ρ (xs ! k)

rows-of : (m : Nat) → List (Solved m (Weighed X)) → Batch Nat (Maybe (Bits m × X))
rows-of m bs = picks m bs λ θ → at-row (row m θ)

------------------------------------------------------------------------
-- 4. From rows to the ends of their paths, as CA20C's `fate`. The tree is followed once for all
-- assignments that agree so far. What was decided before and the fuel are the same for them.

turn : ID → (ID → Bool) → (ID → Bool) ⊎ (ID → Bool)
turn i α = on (α i)
  where
  on : Bool → (ID → Bool) ⊎ (ID → Bool)
  on false = inl α
  on true  = inr α

fates  : Nat → Decisions → Tree A → Batch (ID → Bool) (End A)
fatesC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Batch (ID → Bool) (End A)
fates f δ (ret v)        = own λ _ → [] , won v
fates f δ fail           = own λ _ → [] , lost
fates f δ (choice i l r) = fatesC (decided i δ) f δ i l r
fatesC (just false) f       δ i l r = fates f δ l
fatesC (just true)  f       δ i l r = fates f δ r
fatesC nothing      zero    δ i l r = own λ _ → [] , halted
fatesC nothing      (suc f) δ i l r = divided (turn i) (λ αs → finish (λ _ → step i false) αs (fates f ((i , false) ∷ δ) l αs))
                                                       (λ αs → finish (λ _ → step i true) αs (fates f ((i , true) ∷ δ) r αs))

------------------------------------------------------------------------
-- 5. Both together

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  replays : Batch (Bits m) (End A)
  replays ρs = onto (assigned m ws δ) ρs (fates f δ (tree p) (map (assigned m ws δ) ρs))

  found : Maybe (Bits m × X) → ⊤ ⊎ Bits m
  found nothing        = inl tt
  found (just (ρ , _)) = inr ρ

  routes : Batch (Maybe (Bits m × X)) (Maybe (Won m A))
  routes = divided found nobody λ ρs → finish (with-end m ws δ f p) ρs (replays ρs)

  -- For CA29G's `solved`. The answers are in the order of the numbers.
  routed-all : List (Solved m (Weighed (Bits m → A))) → List Nat → List (Maybe (Won m A))
  routed-all bs ks = go (listed ks (rows-of m bs ks))
    where
    go : List (Maybe (Bits m × (Bits m → A))) → List (Maybe (Won m A))
    go rs = listed rs (routes rs)
