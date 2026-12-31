{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36E: CA36E.Fifth's theorem in the words of the test. The sum over all fours in the order of the names is the theorem's
-- sum, and if no tuple is in five members that the names pick, the theorem's condition holds.
module CA36E.Members where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing)
open import CA29D.Forest using (Family ; at ; module Sums)
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-each ; at-everyone)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA33D.Fourth renaming (module General to Fourth)
open import CA34H.Cliques using (names)
open import CA34H.Right using (sum-over ; pair-sum ; triple-sum ; module Certain)
open import CA35D.Right using (Picked ; All-in)
open import CA35D.Triples using (Four ; four)
open import CA36E.Fifth renaming (module General to Fifth)
open import CA36E.Sums using (quad-sum)

private variable
  A B : Set
  m n : Nat

private
  both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
  both refl refl = refl

  sums-same : (ms : List A) {f g : A → Nat} → ((m : A) → f m ≡ g m) → sum-over ms f ≡ sum-over ms g
  sums-same []       h = refl
  sums-same (m ∷ ms) h = both (sums-same ms h) (h m)

  pairs-same : (ms : List A) {f g : A → A → Nat} → ((k j : A) → f k j ≡ g k j) → pair-sum ms f ≡ pair-sum ms g
  pairs-same []       h = refl
  pairs-same (j ∷ ms) h = both (pairs-same ms h) (sums-same ms (λ k → h k j))

  triples-same : (ms : List A) {f g : A → A → A → Nat} → ((m k j : A) → f m k j ≡ g m k j) → triple-sum ms f ≡ triple-sum ms g
  triples-same []       h = refl
  triples-same (j ∷ ms) h = both (triples-same ms h) (pairs-same ms (λ m k → h m k j))

  pairwise : {xs ys : Family A n} {x y : A} → xs ≡ ys → x ≡ y → (xs , x) ≡ (ys , y)
  pairwise refl refl = refl

  same-family : (xs ys : Family A n) → ((i : Var n) → at xs i ≡ at ys i) → xs ≡ ys
  same-family {n = zero}  _        _        h = refl
  same-family {n = suc n} (xs , x) (ys , y) h = pairwise (same-family xs ys (λ i → h (inr i))) (h (inl tt))

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (with-each ; met-with ; pairs)
  open Numbers d Shows listed meet meet-exact number number-right using (same-number)
  open Fourth d Shows listed meet meet-exact number number-right using (triples ; Thin)
  open Fifth d Shows listed meet meet-exact number number-right using (fours ; Thin₅ ; thin-met)
  open Certain d Shows listed meet meet-exact number number-right using (Few ; few-thin)

  private
    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
    out x y v = fst (meet-exact x y v)

    -- x can be shared first or last.
    spread₂ : (y z x : X) → number (meet (meet y z) x) ≡ number (meet (meet y x) (meet z x))
    spread₂ y z x = same-number (meet (meet y z) x) (meet (meet y x) (meet z x)) λ v →
        (λ p → let q , c = out (meet y z) x v p ; a , b = out y z v q in into (meet y x) (meet z x) v (into y x v a c) (into z x v b c))
      , λ p → let q , r = out (meet y x) (meet z x) v p ; a , c = out y x v q ; b , _ = out z x v r in into (meet y z) x v (into y z v a b) c

    spread₃ : (w y z x : X) → number (meet (meet (meet w y) z) x) ≡ number (meet (meet (meet w x) (meet y x)) (meet z x))
    spread₃ w y z x = same-number (meet (meet (meet w y) z) x) (meet (meet (meet w x) (meet y x)) (meet z x)) λ v →
        (λ p → let q , c = out (meet (meet w y) z) x v p ; r , e = out (meet w y) z v q ; a , b = out w y v r
               in into (meet (meet w x) (meet y x)) (meet z x) v (into (meet w x) (meet y x) v (into w x v a c) (into y x v b c)) (into z x v e c))
      , λ p → let q , r = out (meet (meet w x) (meet y x)) (meet z x) v p ; e , c = out z x v r ; s , t = out (meet w x) (meet y x) v q ; a , _ = out w x v s ; b , _ = out y x v t
              in into (meet (meet w y) z) x v (into (meet w y) z v (into w y v a b) e) c

  ----------------------------------------------------------------------
  -- 1. The sums over names, for any way to give names a member

  private
    each-met : (g : B → X) (ms : Family B m) (x : X) → each (λ b → meet (g b) x) ms ≡ met-with (each g ms) x
    each-met {m = zero}  g _        x = refl
    each-met {m = suc m} g (ms , b) x = pairwise (each-met g ms x) refl

    with-names : (g : B → X) (ms : Family B m) (x : X) → sum-over (names ms) (λ b → number (meet (g b) x)) ≡ with-each (each g ms) x
    with-names {m = zero}  g _        x = refl
    with-names {m = suc m} g (ms , b) x = cong (_+ number (meet (g b) x)) (with-names g ms x)

    pairs-names : (g : B → X) (ms : Family B m) → pair-sum (names ms) (λ k j → number (meet (g k) (g j))) ≡ pairs (each g ms)
    pairs-names {m = zero}  g _        = refl
    pairs-names {m = suc m} g (ms , i) = both (pairs-names g ms) (with-names g ms (g i))

    triples-names : (g : B → X) (ms : Family B m) → triple-sum (names ms) (λ m k j → number (meet (meet (g m) (g k)) (g j))) ≡ triples (each g ms)
    triples-names {m = zero}  g _        = refl
    triples-names {m = suc m} g (ms , i) = both (triples-names g ms)
      (trans (pairs-same (names ms) (λ k j → spread₂ (g k) (g j) (g i))) (trans (pairs-names (λ b → meet (g b) (g i)) ms) (cong pairs (each-met g ms (g i)))))

  fours-names : (g : B → X) (ms : Family B m) → quad-sum (names ms) (λ m k j i → number (meet (meet (meet (g m) (g k)) (g j)) (g i))) ≡ fours (each g ms)
  fours-names {m = zero}  g _        = refl
  fours-names {m = suc m} g (ms , i) = both (fours-names g ms)
    (trans (triples-same (names ms) (λ m k j → spread₃ (g m) (g k) (g j) (g i))) (trans (triples-names (λ b → meet (g b) (g i)) ms) (cong triples (each-met g ms (g i)))))

  ----------------------------------------------------------------------
  -- 2. No tuple in five members

  module _ {n : Nat} (xs : Family X n) where

    everyone-is : each (at xs) (everyone n) ≡ xs
    everyone-is = same-family (each (at xs) (everyone n)) xs λ i → trans (at-each (at xs) (everyone n) i) (cong (at xs) (at-everyone n i))

    -- The members of four, as one
    of-four : Four n → X
    of-four (four a b c e) = meet (meet (meet (at xs a) (at xs b)) (at xs c)) (at xs e)

    fours-are : quad-sum (names (everyone n)) (λ m k j i → number (of-four (four m k j i))) ≡ fours xs
    fours-are = trans (fours-names (at xs) (everyone n)) (cong fours everyone-is)

    None-of-five : A → Set
    None-of-five v = (i j k m l : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ l ∷ []) (names (everyone n)) → All-in (λ i → Shows (at xs i) v) (i ∷ j ∷ k ∷ m ∷ l ∷ []) → ⊥

    private
      few-from : (k : Nat) (ms : List (Var n)) (v : A) → ((is : List (Var n)) → size is ≡ k → Picked is ms → All-in (λ i → Shows (at xs i) v) is → ⊥) → Few xs k ms v
      few-from zero    ms       v h = h [] refl tt tt
      few-from (suc k) []       v h = tt
      few-from (suc k) (i ∷ ms) v h = (λ s → few-from k ms v λ is e p a → h (i ∷ is) (cong suc e) (inl (refl , p)) (s , a)) , few-from (suc k) ms v older
        where
        older : (is : List (Var n)) → size is ≡ suc k → Picked is ms → All-in (λ i → Shows (at xs i) v) is → ⊥
        older []       ()
        older (j ∷ is) e p a = h (j ∷ is) e (inr p) a

      few₅ : (ms : Family (Var n) m) (v : A) → Few xs 5 (names ms) v → Thin₅ (each (at xs) ms) v
      few₅ {m = zero}  _        v h       = tt
      few₅ {m = suc m} (ms , i) v (h , g) = few₅ ms v g , thin-met (each (at xs) ms) (at xs i) v (λ p → few-thin xs ms v (h p))

    thin-if : (v : A) → None-of-five v → Thin₅ xs v
    thin-if v h = subst (λ ys → Thin₅ ys v) everyone-is (few₅ (everyone n) v (few-from 5 (names (everyone n)) v five-of))
      where
      five-of : (is : List (Var n)) → size is ≡ 5 → Picked is (names (everyone n)) → All-in (λ i → Shows (at xs i) v) is → ⊥
      five-of (i ∷ j ∷ k ∷ m ∷ l ∷ []) _ p a = h i j k m l p a
      five-of [] ()
      five-of (_ ∷ []) ()
      five-of (_ ∷ _ ∷ []) ()
      five-of (_ ∷ _ ∷ _ ∷ []) ()
      five-of (_ ∷ _ ∷ _ ∷ _ ∷ []) ()
      five-of (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) ()
