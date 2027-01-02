{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C: two loops with equal rows. Every row names its turn of the loop by a number, the numbers go down, and the first loop has rows in every
-- turn. Then the first loop has exactly the turns where the second one has rows, and the same rows in each.
module CA38C.Stage where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import Kics.Runtime using (_≤_)
open import CA11H.Direct using (when)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA35B.Depths using (not; later)
open import CA35B.Rows using (nums; sift)
open import CA35C.Asked using (Offers)
open import CA36C.Kept using (≤-trans; ≤-suc; ≤-self)
open import CA37C.Depths using (By-depth; leaves)
open import CA38C.Shapes

------------------------------------------------------------------------
-- 1. Lists

Every : {A : Set} → (A → Set) → List A → Set
Every P []       = ⊤
Every P (x ∷ xs) = P x × Every P xs

every : {A : Set} {P Q : A → Set} → ((x : A) → P x → Q x) → (xs : List A) → Every P xs → Every Q xs
every h []       _       = tt
every h (x ∷ xs) (p , r) = h x p , every h xs r

both : {A : Set} {P Q : A → Set} (xs : List A) → Every P xs → Every Q xs → Every (λ x → P x × Q x) xs
both []       _       _       = tt
both (x ∷ xs) (p , r) (q , s) = (p , q) , both xs r s

every-++ : {A : Set} {P : A → Set} (xs : List A) {ys : List A} → Every P xs → Every P ys → Every P (xs ++ ys)
every-++ []       _       q = q
every-++ (x ∷ xs) (p , r) q = p , every-++ xs r q

every-each : {A B : Set} {P : B → Set} (xs : List A) (f : A → List B) → Every (λ x → Every P (f x)) xs → Every P (each xs f)
every-each []       f _       = tt
every-each (x ∷ xs) f (p , r) = every-++ (f x) p (every-each xs f r)

every-left : {A : Set} {P : A → Set} (xs : List A) {ys : List A} → Every P (xs ++ ys) → Every P xs
every-left []       _       = tt
every-left (x ∷ xs) (p , r) = p , every-left xs r

every-right : {A : Set} {P : A → Set} (xs : List A) {ys : List A} → Every P (xs ++ ys) → Every P ys
every-right []       q       = q
every-right (x ∷ xs) (_ , r) = every-right xs r

each-every : {A B : Set} {P : B → Set} (xs : List A) (f : A → List B) → Every P (each xs f) → Every (λ x → Every P (f x)) xs
each-every []       f _ = tt
each-every (x ∷ xs) f p = every-left (f x) p , each-every xs f (every-right (f x) p)

some : {A : Set} → List A → Bool
some []      = false
some (_ ∷ _) = true

Down : List Nat → Set
Down []       = ⊤
Down (x ∷ xs) = Every (λ u → suc u ≤ x) xs × Down xs

private
  numbers-all : {P : Nat → Set} (d : Draw) → Offers P d → Every P (nums d)
  numbers-all (fixed u) h       = h , tt
  numbers-all (ask u d) (h , r) = h , numbers-all d r

offered-all : {P : Nat → Set} (d : Draw) → Offers P d → Every P (nums d)
offered-all = numbers-all

some-left : (d : Draw) → some (nums d) ≡ true
some-left (fixed u) = refl
some-left (ask u d) = refl

-- A draw's numbers go down.
down : (f : By-depth) (m : Nat) → Down (nums (leaves f m))
down f zero    = tt , tt
down f (suc m) with f 0
... | just false = tt , tt
... | just true  = down (later f) m
... | nothing    = numbers-all (leaves (later f) m) (low (later f) m) , down (later f) m

------------------------------------------------------------------------
-- 2. The lemma

private
  ∷-head : {A : Set} {x y : A} {xs ys : List A} → (x ∷ xs) ≡ (y ∷ ys) → x ≡ y
  ∷-head {x = x} e = cong (λ { [] → x ; (x ∷ _) → x }) e

  ∷-tail : {A : Set} {x y : A} {xs ys : List A} → (x ∷ xs) ≡ (y ∷ ys) → xs ≡ ys
  ∷-tail e = cong (λ { [] → [] ; (_ ∷ xs) → xs }) e

  not-nil : {A : Set} {x : A} {xs : List A} → (x ∷ xs) ≡ [] → ⊥
  not-nil ()

  high : (n : Nat) → suc n ≤ n → ⊥
  high (suc n) h = high n h

module _ {R : Set} (key : R → Nat) where

  Turn : (Nat → List R) → Set
  Turn F = (x : Nat) → Every (λ r → key r ≡ x) (F x)

  private
    Lower : Nat → List R → Set
    Lower x = Every (λ r → suc (key r) ≤ x)

    clash : {x : Nat} {r : R} → key r ≡ x → suc (key r) ≤ x → ⊥
    clash {x} e h = high x (subst (λ k → suc k ≤ x) e h)

    split : (x : Nat) (A B : List R) {T U : List R} → Every (λ r → key r ≡ x) A → Every (λ r → key r ≡ x) B → Lower x T → Lower x U → (A ++ T) ≡ (B ++ U) → (A ≡ B) × (T ≡ U)
    split x []       []       _       _       _       _       e = refl , e
    split x []       (r ∷ B)  _       (k , _) t       _       e = ⊥-elim (clash k (fst (subst (Lower x) e t)))
    split x (r ∷ A)  []       (k , _) _       _       u       e = ⊥-elim (clash k (fst (subst (Lower x) (sym e) u)))
    split x (r ∷ A)  (s ∷ B)  (_ , a) (_ , b) t       u       e = by (split x A B a b t u (∷-tail e))
      where
      by : _ → ((r ∷ A) ≡ (s ∷ B)) × _
      by (p , q) = trans (cong (_∷ A) (∷-head e)) (cong (s ∷_) p) , q

    lower : (x : Nat) (F : Nat → List R) → Turn F → (xs : List Nat) → Every (λ u → suc u ≤ x) xs → Lower x (each xs F)
    lower x F k xs h = every-each xs F (every (λ u u< → every (λ r e → subst (λ v → suc v ≤ x) (sym e) u<) (F u) (k u)) xs h)

  stage : (F′ F : Nat → List R) → Turn F′ → Turn F → ((x : Nat) → some (F′ x) ≡ true) → (X′ X : List Nat) → Down X′ → Down X → each X′ F′ ≡ each X F
        → (X′ ≡ sift (λ x → some (F x)) X) × Every (λ x → F′ x ≡ F x) X′
  stage F′ F k′ k n []        []      _  _ e = refl , tt
  stage F′ F k′ k n (x′ ∷ X′) []      _  _ e = ⊥-elim (by (F′ x′) (n x′) e)
    where
    by : (rs : List R) → some rs ≡ true → (rs ++ each X′ F′) ≡ [] → ⊥
    by []      () _
    by (_ ∷ _) _  ()
  stage F′ F k′ k n X′ (x ∷ X) d′ (h , d) e = by (F x) refl
    where
    Goal = (X′ ≡ sift (λ x → some (F x)) (x ∷ X)) × Every (λ x → F′ x ≡ F x) X′
    by : (rs : List R) → F x ≡ rs → Goal
    by [] q = let a , b = stage F′ F k′ k n X′ X d′ d (trans e (cong (_++ each X F) q)) in trans a (sym (cong (λ c → when c (x ∷ []) ++ sift (λ x → some (F x)) X) (cong some q))) , b
    by (r ∷ rs) q = first X′ d′ e
      where
      first : (X″ : List Nat) → Down X″ → each X″ F′ ≡ each (x ∷ X) F → (X″ ≡ sift (λ x → some (F x)) (x ∷ X)) × Every (λ x → F′ x ≡ F x) X″
      first [] _ e = ⊥-elim (not-nil (sym (trans e (cong (_++ each X F) q))))
      first (x′ ∷ X″) (h′ , d″) e = same-turn x′ (turn (F′ x′) refl) h′ e
        where
        turn : (rs′ : List R) → F′ x′ ≡ rs′ → x′ ≡ x
        turn [] q′ = ⊥-elim (absurd (trans (sym (cong some q′)) (n x′)))
          where
          absurd : false ≡ true → ⊥
          absurd ()
        turn (r′ ∷ rs′) q′ = trans (sym (fst (subst (Every (λ r → key r ≡ x′)) q′ (k′ x′))))
          (trans (cong key (∷-head (trans (sym (cong (_++ each X″ F′) q′)) (trans e (cong (_++ each X F) q))))) (fst (subst (Every (λ r → key r ≡ x)) q (k x))))
        same-turn : (y : Nat) → y ≡ x → Every (λ u → suc u ≤ y) X″ → each (y ∷ X″) F′ ≡ each (x ∷ X) F → ((y ∷ X″) ≡ sift (λ x → some (F x)) (x ∷ X)) × Every (λ x → F′ x ≡ F x) (y ∷ X″)
        same-turn y refl h′ e = let a , b = split x (F′ x) (F x) (k′ x) (k x) (lower x F′ k′ X″ h′) (lower x F k X h) e
                                    c , g = stage F′ F k′ k n X″ X d″ d b in
          trans (cong (x ∷_) c) (sym (cong (λ c → when c (x ∷ []) ++ sift (λ x → some (F x)) X) (cong some q))) , a , g
