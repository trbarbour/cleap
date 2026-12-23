{-# OPTIONS --safe --cubical-compatible #-}

-- HANDWRITTEN runtime: identities, computation trees and bounded search.
-- The generated programs of Kics.Examples run on it.
module Kics.Runtime where

open import Kics.Base

-- A supply is a path. A choice made at supply `s` is identified by `s`, and the
-- computations inside it are given `left s` and `right s`.
Supply ID : Set
Supply = List Bool
ID     = List Bool

left right : Supply → Supply
left  s = false ∷ s
right s = true  ∷ s

ident : Supply → ID
ident s = s

-- A shared binding: the argument is built once, at one supply, and every use
-- receives that one value.
shareᴸ : {A B : Set} → A → (A → B) → B
shareᴸ e body = body e

-- What an observation leaves to be searched.
data Tree (A : Set) : Set where
  ret    : A → Tree A
  choice : ID → Tree A → Tree A → Tree A
  fail   : Tree A

infixl 1 _>>=ᵀ_
_>>=ᵀ_ : {A B : Set} → Tree A → (A → Tree B) → Tree B
ret a        >>=ᵀ k = k a
choice i l r >>=ᵀ k = choice i (l >>=ᵀ k) (r >>=ᵀ k)
fail         >>=ᵀ k = fail

mapᵀ : {A B : Set} → (A → B) → Tree A → Tree B
mapᵀ f t = t >>=ᵀ λ a → ret (f a)

-- The choices already made on the current path: `false` is the left branch.
Decisions : Set
Decisions = List (ID × Bool)

sameID : ID → ID → Bool
sameID []          []          = true
sameID (false ∷ i) (false ∷ j) = sameID i j
sameID (true ∷ i)  (true ∷ j)  = sameID i j
sameID _           _           = false

decided : ID → Decisions → Maybe Bool
decided i []            = nothing
decided i ((j , b) ∷ δ) with sameID i j
... | true  = just b
... | false = decided i δ

-- `Derivation δ t v`: the ways of reaching the value `v` in `t` that agree with
-- `δ`. It mentions neither fuel nor the search.
Derivation  : {A : Set} → Decisions → Tree A → A → Set
DerivationC : {A : Set} → Maybe Bool → Decisions → ID → Tree A → Tree A → A → Set
Derivation δ (ret w)        v = w ≡ v
Derivation δ (choice i l r) v = DerivationC (decided i δ) δ i l r v
Derivation δ fail           v = ⊥
DerivationC (just false) δ i l r v = Derivation δ l v
DerivationC (just true)  δ i l r v = Derivation δ r v
DerivationC nothing      δ i l r v =
  Derivation ((i , false) ∷ δ) l v ⊎ Derivation ((i , true) ∷ δ) r v

data Status : Set where
  exhausted cut : Status

both : Status → Status → Status
both exhausted q = q
both cut       _ = cut

record Outcome (A : Set) : Set where
  constructor outcome
  field
    answers : List A
    status  : Status
open Outcome public

join : {A : Set} → Outcome A → Outcome A → Outcome A
join (outcome xs p) (outcome ys q) = outcome (xs ++ ys) (both p q)

-- Depth-first search. Fuel bounds the number of open choices on one path; a
-- choice already decided on the path is followed and costs nothing.
search  : {A : Set} → Nat → Decisions → Tree A → Outcome A
searchC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Outcome A
search n δ (ret v)        = outcome (v ∷ []) exhausted
search n δ (choice i l r) = searchC (decided i δ) n δ i l r
search n δ fail           = outcome [] exhausted
searchC (just false) n       δ i l r = search n δ l
searchC (just true)  n       δ i l r = search n δ r
searchC nothing      zero    δ i l r = outcome [] cut
searchC nothing      (suc n) δ i l r =
  join (search n ((i , false) ∷ δ) l) (search n ((i , true) ∷ δ) r)

-- Every answer reported has a derivation, whatever the status.
sound  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
       → v ∈ answers (search n δ t) → Derivation δ t v
soundC : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
       → v ∈ answers (searchC m n δ i l r) → DerivationC m δ i l r v
sound n δ (ret w)        (inl p) = p
sound n δ (choice i l r) m       = soundC (decided i δ) n δ i l r m
soundC (just false) n       δ i l r m = sound n δ l m
soundC (just true)  n       δ i l r m = sound n δ r m
soundC nothing      (suc n) δ i l r m
  with ∈-++⁻ (answers (search n ((i , false) ∷ δ) l)) m
... | inl a = inl (sound n _ l a)
... | inr b = inr (sound n _ r b)

-- Defined by recursion rather than as an equation: matching on `cut ≡ exhausted`
-- would not compute under transport in Cubical Agda.
Exhausted : Status → Set
Exhausted exhausted = ⊤
Exhausted cut       = ⊥

both-exhausted : (p q : Status) → Exhausted (both p q) → Exhausted p × Exhausted q
both-exhausted exhausted exhausted e = tt , tt

-- An exhausted search missed nothing. No such statement holds for `cut`.
complete  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
          → Exhausted (status (search n δ t)) → Derivation δ t v → v ∈ answers (search n δ t)
completeC : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
          → Exhausted (status (searchC m n δ i l r))
          → DerivationC m δ i l r v → v ∈ answers (searchC m n δ i l r)
complete n δ (ret w)        e d = inl d
complete n δ (choice i l r) e d = completeC (decided i δ) n δ i l r e d
completeC (just false) n       δ i l r e d = complete n δ l e d
completeC (just true)  n       δ i l r e d = complete n δ r e d
completeC nothing      zero    δ i l r () d
completeC nothing      (suc n) δ i l r e d
  with both-exhausted (status (search n ((i , false) ∷ δ) l))
                      (status (search n ((i , true) ∷ δ) r)) e
completeC nothing (suc n) δ i l r e (inl a) | p , q =
  ∈-++ˡ (answers (search n ((i , false) ∷ δ) l)) (complete n _ l p a)
completeC nothing (suc n) δ i l r e (inr b) | p , q =
  ∈-++ʳ (answers (search n ((i , false) ∷ δ) l)) (complete n _ r q b)

-- What a client receives. Only `every` lets it conclude absence, and `every`
-- can be built only from an exhausted search or a proof of its own.
data Verdict {A : Set} (t : Tree A) : Set where
  every : (vs : List A) → ({v : A} → v ∈ vs → Derivation [] t v)
        → ({v : A} → Derivation [] t v → v ∈ vs) → Verdict t
  some  : (vs : List A) → ({v : A} → v ∈ vs → Derivation [] t v) → Verdict t

run : {A : Set} → Nat → (t : Tree A) → Verdict t
run n t = decide (status (search n [] t)) (λ e → e)
  where
  decide : (s : Status) → (Exhausted s → Exhausted (status (search n [] t))) → Verdict t
  decide exhausted e = every (answers (search n [] t)) (sound n [] t) (complete n [] t (e tt))
  decide cut       _ = some  (answers (search n [] t)) (sound n [] t)

NoAnswer : {A : Set} → Tree A → Set
NoAnswer {A} t = (v : A) → Derivation [] t v → ⊥

-- The proof of absence, when the verdict carries one.
Absence : {A : Set} {t : Tree A} → Verdict t → Set
Absence {t = t} (every [] _ _) = NoAnswer t
Absence         _              = ⊤

absence : {A : Set} {t : Tree A} (r : Verdict t) → Absence r
absence (every []      _ c) = λ v d → c d
absence (every (_ ∷ _) _ _) = tt
absence (some _ _)          = tt
