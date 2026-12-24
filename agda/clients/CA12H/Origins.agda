{-# OPTIONS --safe --cubical-compatible #-}

-- The labelled relation between a program's tree and a handwritten tree of origins.
-- A tree names its choices by identities, which are the generator's affair. `number`
-- replaces each by its place in the order in which they are first met. Two theorems
-- say what is lost thereby: nothing but the names.
module CA12H.Origins where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym; subst)
open import Kics.Runtime
open import Link.States using (sameID-true; sameID-refl)
open import CA12H.Expected using (Sited; leaf; draw; none)

------------------------------------------------------------------------
-- The place of an identity in a list, and the list with it

place : ID → List ID → Nat × List ID
placeC : Bool → ID → ID → List ID → Nat × List ID
place i []       = zero , (i ∷ [])
place i (j ∷ js) = placeC (sameID i j) i j js
placeC true  i j js = zero , (j ∷ js)
placeC false i j js = suc (fst (place i js)) , (j ∷ snd (place i js))

number : {A : Set} → List ID → Tree A → Sited A × List ID
number js (ret a)        = leaf a , js
number js fail           = none , js
number js (choice i l r) =
  let p = place i js ; a = number (snd p) l ; b = number (snd a) r
  in draw (fst p) (fst a) (fst b) , snd b

origins : {A : Set} → Tree A → Sited A
origins t = fst (number [] t)

------------------------------------------------------------------------
-- 1. Other names don't matter: a renaming that keeps different identities apart
-- gives the same origins. So trees with different origins are no renamings of
-- one another.

rename : {A : Set} → (ID → ID) → Tree A → Tree A
rename ρ (ret a)        = ret a
rename ρ (choice i l r) = choice (ρ i) (rename ρ l) (rename ρ r)
rename ρ fail           = fail

Separating : (ID → ID) → Set
Separating ρ = (i j : ID) → sameID (ρ i) (ρ j) ≡ sameID i j

all : (ID → ID) → List ID → List ID
all ρ []       = []
all ρ (i ∷ is) = ρ i ∷ all ρ is

module _ (ρ : ID → ID) (separating : Separating ρ) where

  place-renamed : (i : ID) (js : List ID) → place (ρ i) (all ρ js) ≡ (fst (place i js) , all ρ (snd (place i js)))
  place-renamed i []       = refl
  place-renamed i (j ∷ js) = trans (cong (λ b → placeC b (ρ i) (ρ j) (all ρ js)) (separating i j)) (by (sameID i j))
    where
    by : (b : Bool) → placeC b (ρ i) (ρ j) (all ρ js) ≡ (fst (placeC b i j js) , all ρ (snd (placeC b i j js)))
    by true  = refl
    by false = cong (λ p → suc (fst p) , (ρ j ∷ snd p)) (place-renamed i js)

  number-renamed : {A : Set} (js : List ID) (t : Tree A)
                 → number (all ρ js) (rename ρ t) ≡ (fst (number js t) , all ρ (snd (number js t)))
  number-renamed js (ret a)        = refl
  number-renamed js fail           = refl
  number-renamed js (choice i l r) = trans
    (cong (λ p → let a = number (snd p) (rename ρ l) ; b = number (snd a) (rename ρ r) in draw (fst p) (fst a) (fst b) , snd b)
      (place-renamed i js))
    (trans
      (cong (λ a → let b = number (snd a) (rename ρ r) in draw (fst (place i js)) (fst a) (fst b) , snd b)
        (number-renamed (snd (place i js)) l))
      (cong (λ b → draw (fst (place i js)) (fst (number (snd (place i js)) l)) (fst b) , snd b)
        (number-renamed (snd (number (snd (place i js)) l)) r)))

  origins-renamed : {A : Set} (t : Tree A) → origins (rename ρ t) ≡ origins t
  origins-renamed t = cong fst (number-renamed [] t)

------------------------------------------------------------------------
-- 2. Nothing else is lost: the tree comes back from its origins and the list of the
-- identities that were met.

at : List ID → Nat → ID
at []       n       = []
at (j ∷ js) zero    = j
at (j ∷ js) (suc n) = at js n

named : {A : Set} → List ID → Sited A → Tree A
named js (leaf a)     = ret a
named js (draw n l r) = choice (at js n) (named js l) (named js r)
named js none         = fail

-- `Within js ks`: the list has only grown at its end.
Within : List ID → List ID → Set
Within js ks = Σ (List ID) λ ls → js ++ ls ≡ ks

++-[] : (js : List ID) → js ++ [] ≡ js
++-[] []       = refl
++-[] (j ∷ js) = cong (j ∷_) (++-[] js)

++-assoc : (js ks ls : List ID) → (js ++ ks) ++ ls ≡ js ++ (ks ++ ls)
++-assoc []       ks ls = refl
++-assoc (j ∷ js) ks ls = cong (j ∷_) (++-assoc js ks ls)

within-refl : (js : List ID) → Within js js
within-refl js = [] , ++-[] js

within-trans : {js ks ls : List ID} → Within js ks → Within ks ls → Within js ls
within-trans {js} (a , p) (b , q) = (a ++ b) , trans (sym (++-assoc js a b)) (trans (cong (_++ b) p) q)

infix 4 _<ˡ_
_<ˡ_ : Nat → List ID → Set
n     <ˡ []       = ⊥
zero  <ˡ (_ ∷ js) = ⊤
suc n <ˡ (_ ∷ js) = n <ˡ js

place-within : (i : ID) (js : List ID) → Within js (snd (place i js))
place-within i []       = (i ∷ []) , refl
place-within i (j ∷ js) = by (sameID i j)
  where
  by : (b : Bool) → Within (j ∷ js) (snd (placeC b i j js))
  by true  = within-refl (j ∷ js)
  by false = fst (place-within i js) , cong (j ∷_) (snd (place-within i js))

place-found : (i : ID) (js : List ID) → (fst (place i js) <ˡ snd (place i js)) × (at (snd (place i js)) (fst (place i js)) ≡ i)
place-found i []       = tt , refl
place-found i (j ∷ js) = by (sameID i j) refl
  where
  by : (b : Bool) → sameID i j ≡ b
     → (fst (placeC b i j js) <ˡ snd (placeC b i j js)) × (at (snd (placeC b i j js)) (fst (placeC b i j js)) ≡ i)
  by true  e = tt , sym (sameID-true i j e)
  by false e = place-found i js

at-front : (n : Nat) (js ls : List ID) → n <ˡ js → at (js ++ ls) n ≡ at js n
at-front n       []       ls ()
at-front zero    (j ∷ js) ls p = refl
at-front (suc n) (j ∷ js) ls p = at-front n js ls p

number-within : {A : Set} (js : List ID) (t : Tree A) → Within js (snd (number js t))
number-within js (ret a)        = within-refl js
number-within js fail           = within-refl js
number-within js (choice i l r) =
  within-trans (place-within i js) (within-trans (number-within _ l) (number-within _ r))

-- With the list as it is at any later time.
named-number : {A : Set} (js ks : List ID) (t : Tree A) → Within (snd (number js t)) ks → named ks (fst (number js t)) ≡ t
named-number js ks (ret a)        w = refl
named-number js ks fail           w = refl
named-number js ks (choice i l r) w = three i-back
    (named-number js₁ ks l (within-trans (number-within js₂ r) w)) (named-number js₂ ks r w)
  where
  js₁ = snd (place i js)
  js₂ = snd (number js₁ l)
  i-in : Within js₁ ks
  i-in = within-trans (number-within js₁ l) (within-trans (number-within js₂ r) w)
  i-back : at ks (fst (place i js)) ≡ i
  i-back = trans (cong (λ ls → at ls (fst (place i js))) (sym (snd i-in)))
          (trans (at-front (fst (place i js)) js₁ (fst i-in) (fst (place-found i js))) (snd (place-found i js)))
  three : ∀ {i′ l′ r′} → i′ ≡ i → l′ ≡ l → r′ ≡ r → choice i′ l′ r′ ≡ choice i l r
  three refl refl refl = refl

origins-back : {A : Set} (t : Tree A) → named (snd (number [] t)) (origins t) ≡ t
origins-back t = named-number [] _ t (within-refl _)

-- The list holds no identity twice, so different numbers stand for different ones.
Absent : ID → List ID → Set
Absent i []       = ⊤
Absent i (j ∷ js) = (sameID i j ≡ false) × Absent i js

Distinct : List ID → Set
Distinct []       = ⊤
Distinct (j ∷ js) = Absent j js × Distinct js

sameID-sym : (i j : ID) → sameID i j ≡ sameID j i
sameID-sym []          []          = refl
sameID-sym []          (false ∷ _) = refl
sameID-sym []          (true ∷ _)  = refl
sameID-sym (false ∷ _) []          = refl
sameID-sym (true ∷ _)  []          = refl
sameID-sym (false ∷ i) (false ∷ j) = sameID-sym i j
sameID-sym (false ∷ _) (true ∷ _)  = refl
sameID-sym (true ∷ _)  (false ∷ _) = refl
sameID-sym (true ∷ i)  (true ∷ j)  = sameID-sym i j

place-absent : (h i : ID) (js : List ID) → sameID h i ≡ false → Absent h js → Absent h (snd (place i js))
place-absent h i []       e a       = e , tt
place-absent h i (j ∷ js) e (d , a) = by (sameID i j)
  where
  by : (b : Bool) → Absent h (snd (placeC b i j js))
  by true  = d , a
  by false = d , place-absent h i js e a

place-distinct : (i : ID) (js : List ID) → Distinct js → Distinct (snd (place i js))
place-distinct i []       d       = tt , tt
place-distinct i (j ∷ js) (a , d) = by (sameID i j) refl
  where
  by : (b : Bool) → sameID i j ≡ b → Distinct (snd (placeC b i j js))
  by true  e = a , d
  by false e = place-absent j i js (trans (sameID-sym j i) e) a , place-distinct i js d

number-distinct : {A : Set} (js : List ID) (t : Tree A) → Distinct js → Distinct (snd (number js t))
number-distinct js (ret a)        d = d
number-distinct js fail           d = d
number-distinct js (choice i l r) d = number-distinct _ r (number-distinct _ l (place-distinct i js d))

-- Together: two trees with the same origins are one tree of origins under two lists
-- of names, neither of which has a repetition.
record SameUpToNames {A : Set} (t u : Tree A) : Set where
  constructor up-to-names
  field
    shape         : Sited A
    names names′  : List ID
    first         : named names shape ≡ t
    second        : named names′ shape ≡ u
    apart         : Distinct names
    apart′        : Distinct names′

same-origins : {A : Set} (t u : Tree A) → origins t ≡ origins u → SameUpToNames t u
same-origins t u e = up-to-names (origins t) (snd (number [] t)) (snd (number [] u))
  (origins-back t) (trans (cong (named (snd (number [] u))) e) (origins-back u))
  (number-distinct [] t tt) (number-distinct [] u tt)
