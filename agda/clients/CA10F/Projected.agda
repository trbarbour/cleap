{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10F, the two ways to one field of `triangle`: look at the first field alone,
-- or complete every pair and drop the second one. The first has each number once. The
-- second has the number a in a + 1 positions, and needs the fuel of the pairs.
module CA10F.Projected where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Statement using (flip≅)
open import Meaning.Demand using (_yields_)
open import Search.Certificate using (complete)
open import CA10F.Workload
open import CA10F.Linked
open import CA10F.Exact

------------------------------------------------------------------------
-- Mapping a tree maps the answers of its search, at every fuel

mapped : {A B : Set} → (A → B) → Outcome A → Outcome B
mapped g (outcome xs s) = outcome (each xs λ x → one (g x)) s

private
  each-++ : {A B : Set} (g : A → List B) (xs ys : List A) → each (xs ++ ys) g ≡ (each xs g ++ each ys g)
  each-++ g []       ys = refl
  each-++ g (x ∷ xs) ys = trans (cong (g x ++_) (each-++ g xs ys)) (assoc (g x) (each xs g) (each ys g))
    where
    assoc : {B : Set} (as bs cs : List B) → (as ++ (bs ++ cs)) ≡ ((as ++ bs) ++ cs)
    assoc []       bs cs = refl
    assoc (a ∷ as) bs cs = cong (a ∷_) (assoc as bs cs)

  mapped-join : {A B : Set} (g : A → B) (o p : Outcome A) → join (mapped g o) (mapped g p) ≡ mapped g (join o p)
  mapped-join g (outcome xs s) (outcome ys t) = cong (λ zs → outcome zs (both s t)) (sym (each-++ (λ x → one (g x)) xs ys))

  both≡ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  both≡ f refl refl = refl

search-mapped  : {A B : Set} (g : A → B) (n : Nat) (δ : Decisions) (t : Tree A) → search n δ (mapᵀ g t) ≡ mapped g (search n δ t)
search-mappedC : {A B : Set} (g : A → B) (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
               → searchC d n δ i (mapᵀ g l) (mapᵀ g r) ≡ mapped g (searchC d n δ i l r)
search-mapped g n δ (ret a)        = refl
search-mapped g n δ (choice i l r) = search-mappedC g (decided i δ) n δ i l r
search-mapped g n δ fail           = refl
search-mappedC g (just false) n       δ i l r = search-mapped g n δ l
search-mappedC g (just true)  n       δ i l r = search-mapped g n δ r
search-mappedC g nothing      zero    δ i l r = refl
search-mappedC g nothing      (suc n) δ i l r = trans (both≡ join (search-mapped g n _ l) (search-mapped g n _ r))
  (mapped-join g (search n ((i , false) ∷ δ) l) (search n ((i , true) ∷ δ) r))

-- So a cut shows as a cut, and a number is there once for each completed pair.
mapped-first-is : (n fuel : Nat) → mapped-result n fuel ≡ mapped fst (result full n fuel)
mapped-first-is n fuel = search-mapped fst fuel [] (tree full n)

------------------------------------------------------------------------
-- The multiplicities, for every number

mapped-copies : (n a : Nat) → a ∈ answers (mapped-result n (suc n)) ≅ Σ Nat λ b → (b ≤ a) × (a ≤ n)
mapped-copies n a = subst (λ o → a ∈ answers o ≅ Σ Nat λ b → (b ≤ a) × (a ≤ n)) (sym (trans (mapped-first-is n (suc n)) (cong (mapped fst) (pairs-found n (suc n) (≤-refl n)))))
  (∈-each (pairs n) _ ∘≅ Σ≅ (λ p → ×≅ id≅ ∈-one) ∘≅ iso
    (λ { ((_ , b) , m , refl) → b , m }) (λ { (b , m) → (a , b) , m , refl }) (λ { (_ , _ , refl) → refl }) (λ _ → refl)
  ∘≅ Σ≅ λ b → pairs≅ n a b)

first-copies : (n a : Nat) → a ∈ answers (result lazy-first n n) ≅ a ≤ n
first-copies n a = subst (λ o → a ∈ answers o ≅ a ≤ n) (sym (firsts-found n n (≤-refl n)))
  (∈-each (down n) _ ∘≅ Σ≅ (λ x → ×≅ (down≅ n x) ∈-one) ∘≅ iso
    (λ { (_ , p , refl) → p }) (λ p → a , p , refl) (λ { (_ , _ , refl) → refl }) (λ _ → refl))

-- What the source says of the field alone: `x` is drawn, and nobody asks for the rest.
first-yields : (n a : Nat) → _yields_ {type lazy-first} (source-of lazy-first n) a ≅ a ≤ n
first-yields n a = flip≅ (complete (certified lazy-first n n) (subst Exhausted (sym (lazy-first-needs-less n)) tt)) ∘≅ first-copies n a

-- The second field alone keeps a position for each number drawn that allows it.
second-copies : (n b : Nat) → b ∈ answers (result lazy-second n (suc n)) ≅ Σ Nat λ a → (a ≤ n) × (b ≤ a)
second-copies n b = subst (λ o → b ∈ answers o ≅ Σ Nat λ a → (a ≤ n) × (b ≤ a)) (sym (seconds-found n (suc n) (≤-refl n)))
  (∈-each (down n) _ ∘≅ Σ≅ λ x → ×≅ (down≅ n x) (∈-each (down x) _ ∘≅ Σ≅ (λ y → ×≅ (down≅ x y) ∈-one) ∘≅ iso
    (λ { (_ , p , refl) → p }) (λ p → b , p , refl) (λ { (_ , _ , refl) → refl }) (λ _ → refl)))

------------------------------------------------------------------------
-- By hand

_ : result lazy-first 2 2 ≡ outcome (2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl
_ : mapped-result 2 2 ≡ outcome (2 ∷ 0 ∷ []) cut
_ = refl
_ : mapped-result 2 3 ≡ outcome (2 ∷ 2 ∷ 2 ∷ 1 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl
_ : result lazy-second 2 3 ≡ outcome (2 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []) exhausted
_ = refl
