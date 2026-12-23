{-# OPTIONS --safe --cubical-compatible #-}

-- HANDWRITTEN runtime: identities, computation trees and bounded search.
-- The generated programs of Kics.Examples run on it.
module Kics.Runtime where

open import Kics.Base
open import Kics.Bag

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

-- Defined by recursion rather than as an equation: matching on `cut ≡ exhausted`
-- would not compute under transport in Cubical Agda.
Exhausted : Status → Set
Exhausted exhausted = ⊤
Exhausted cut       = ⊥

both-exhausted : (p q : Status) → Exhausted (both p q) → Exhausted p × Exhausted q
both-exhausted exhausted exhausted e = tt , tt

-- Every reported position has a derivation, whatever the status, and two
-- positions never have the same one: `find` gets the position back.
sound  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
       → v ∈ answers (search n δ t) → Derivation δ t v
soundC : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
       → v ∈ answers (searchC m n δ i l r) → DerivationC m δ i l r v
soundJ : {A : Set} {v : A} (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
       → (v ∈ answers (search n ((i , false) ∷ δ) l)) ⊎ (v ∈ answers (search n ((i , true) ∷ δ) r))
       → DerivationC nothing δ i l r v
sound n δ (ret w)        (inl p) = p
sound n δ (choice i l r) m       = soundC (decided i δ) n δ i l r m
soundC (just false) n       δ i l r m = sound n δ l m
soundC (just true)  n       δ i l r m = sound n δ r m
soundC nothing      (suc n) δ i l r m = soundJ n δ i l r (∈-++⁻ (answers (search n ((i , false) ∷ δ) l)) m)
soundJ n δ i l r (inl a) = inl (sound n _ l a)
soundJ n δ i l r (inr b) = inr (sound n _ r b)

mapMaybe : {A B : Set} → (A → B) → Maybe A → Maybe B
mapMaybe f nothing  = nothing
mapMaybe f (just a) = just (f a)

find  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
      → Derivation δ t v → Maybe (v ∈ answers (search n δ t))
findC : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
      → DerivationC m δ i l r v → Maybe (v ∈ answers (searchC m n δ i l r))
find n δ (ret w)        d = just (inl d)
find n δ (choice i l r) d = findC (decided i δ) n δ i l r d
findC (just false) n       δ i l r d       = find n δ l d
findC (just true)  n       δ i l r d       = find n δ r d
findC nothing      zero    δ i l r d       = nothing
findC nothing      (suc n) δ i l r (inl a) = mapMaybe (∈-++ˡ (answers (search n ((i , false) ∷ δ) l))) (find n _ l a)
findC nothing      (suc n) δ i l r (inr b) = mapMaybe (∈-++ʳ (answers (search n ((i , false) ∷ δ) l))) (find n _ r b)

find-sound  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
            → (m : v ∈ answers (search n δ t)) → find n δ t (sound n δ t m) ≡ just m
find-soundC : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
            → (p : v ∈ answers (searchC m n δ i l r)) → findC m n δ i l r (soundC m n δ i l r p) ≡ just p
find-soundJ : {A : Set} {v : A} (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
            → (p : (v ∈ answers (search n ((i , false) ∷ δ) l)) ⊎ (v ∈ answers (search n ((i , true) ∷ δ) r)))
            → findC nothing (suc n) δ i l r (soundJ n δ i l r p)
            ≡ just (∈-++⁺ (answers (search n ((i , false) ∷ δ) l)) p)
find-sound n δ (ret w)        (inl p) = refl
find-sound n δ (choice i l r) m       = find-soundC (decided i δ) n δ i l r m
find-soundC (just false) n       δ i l r p = find-sound n δ l p
find-soundC (just true)  n       δ i l r p = find-sound n δ r p
find-soundC nothing      (suc n) δ i l r p =
  trans (find-soundJ n δ i l r (∈-++⁻ xs p)) (cong just (from-to (∈-++ xs) p))
  where xs = answers (search n ((i , false) ∷ δ) l)
find-soundJ n δ i l r (inl a) = cong (mapMaybe _) (find-sound n _ l a)
find-soundJ n δ i l r (inr b) = cong (mapMaybe _) (find-sound n _ r b)

-- An exhausted search missed nothing and doubled nothing: its positions are, one
-- to one, the derivations. No such statement holds for `cut`.
exact  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
       → Exhausted (status (search n δ t)) → v ∈ answers (search n δ t) ≅ Derivation δ t v
exactC : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
       → Exhausted (status (searchC m n δ i l r))
       → v ∈ answers (searchC m n δ i l r) ≅ DerivationC m δ i l r v
exact n δ (ret w)        e = ∈-one
exact n δ (choice i l r) e = exactC (decided i δ) n δ i l r e
exact n δ fail           e = id≅
exactC (just false) n       δ i l r e = exact n δ l e
exactC (just true)  n       δ i l r e = exact n δ r e
exactC nothing      (suc n) δ i l r e =
  ∈-++ (answers (search n ((i , false) ∷ δ) l)) ∘≅ (exact n _ l (fst ends) ⊎≅ exact n _ r (snd ends))
  where ends = both-exhausted (status (search n ((i , false) ∷ δ) l))
                              (status (search n ((i , true) ∷ δ) r)) e

------------------------------------------------------------------------
-- Enough fuel. The height counts every choice on a path, also one met before,
-- which the search follows for free. So it is enough, and may be more than that.

infix 4 _≤_
_≤_ : Nat → Nat → Set
zero  ≤ n     = ⊤
suc m ≤ zero  = ⊥
suc m ≤ suc n = m ≤ n

max : Nat → Nat → Nat
max zero    n       = n
max (suc m) zero    = suc m
max (suc m) (suc n) = suc (max m n)

≤-refl : (n : Nat) → n ≤ n
≤-refl zero    = tt
≤-refl (suc n) = ≤-refl n

≤-suc : (m n : Nat) → m ≤ n → m ≤ suc n
≤-suc zero    n       p = tt
≤-suc (suc m) (suc n) p = ≤-suc m n p

max-≤ : (m n k : Nat) → max m n ≤ k → (m ≤ k) × (n ≤ k)
max-≤ zero    n       k       p = tt , p
max-≤ (suc m) zero    k       p = p , tt
max-≤ (suc m) (suc n) (suc k) p = max-≤ m n k p

height : {A : Set} → Tree A → Nat
height (ret _)        = zero
height (choice _ l r) = suc (max (height l) (height r))
height fail           = zero

exhausts  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → height t ≤ n → Exhausted (status (search n δ t))
exhaustsC : {A : Set} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
          → suc (max (height l) (height r)) ≤ n → Exhausted (status (searchC m n δ i l r))
exhausts n δ (ret _)        h = tt
exhausts n δ (choice i l r) h = exhaustsC (decided i δ) n δ i l r h
exhausts n δ fail           h = tt
exhaustsC m (suc n) δ i l r h with max-≤ (height l) (height r) n h
exhaustsC (just false) (suc n) δ i l r h | a , b = exhausts (suc n) δ l (≤-suc (height l) n a)
exhaustsC (just true)  (suc n) δ i l r h | a , b = exhausts (suc n) δ r (≤-suc (height r) n b)
exhaustsC nothing      (suc n) δ i l r h | a , b =
  both-done (status (search n _ l)) _ (exhausts n _ l a) (exhausts n _ r b)
  where
  both-done : (p q : Status) → Exhausted p → Exhausted q → Exhausted (both p q)
  both-done exhausted exhausted _ _ = tt

------------------------------------------------------------------------
-- What a client receives. Only `every` lets it conclude absence or count
-- derivations, and it can be built only with the correspondence. `some` promises
-- less than `search` gives: its map may send two positions to one derivation, so a
-- client must not count with it. That `search` never does this is `find-sound`.

data Verdict {A : Set} (t : Tree A) : Set where
  every : (vs : List A) → ({v : A} → v ∈ vs ≅ Derivation [] t v) → Verdict t
  some  : (vs : List A) → ({v : A} → v ∈ vs → Derivation [] t v) → Verdict t

run : {A : Set} → Nat → (t : Tree A) → Verdict t
run n t = decide (status (search n [] t)) (λ e → e)
  where
  decide : (s : Status) → (Exhausted s → Exhausted (status (search n [] t))) → Verdict t
  decide exhausted e = every (answers (search n [] t)) (exact n [] t (e tt))
  decide cut       _ = some  (answers (search n [] t)) (sound n [] t)

-- A tree is finite, so all of it can always be searched.
Everything : {A : Set} → Tree A → Set
Everything {A} t = Σ (List A) λ vs → {v : A} → v ∈ vs ≅ Derivation [] t v

runAll : {A : Set} (t : Tree A) → Everything t
runAll t = answers (search (height t) [] t) , exact (height t) [] t (exhausts (height t) [] t (≤-refl (height t)))

NoAnswer : {A : Set} → Tree A → Set
NoAnswer {A} t = (v : A) → Derivation [] t v → ⊥

-- The proof of absence, when the verdict carries one.
Absence : {A : Set} {t : Tree A} → Verdict t → Set
Absence {t = t} (every [] _) = NoAnswer t
Absence         _              = ⊤

absence : {A : Set} {t : Tree A} (r : Verdict t) → Absence r
absence (every []      c) = λ v d → from c d
absence (every (_ ∷ _) _) = tt
absence (some _ _)          = tt
