{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38K: direct counting by region can't need more solves than direct counting of all blocks (`no-dearer`). All regions together have at most as
-- many choices of two or more members. This holds for any ledger, sound or not. And n blocks have no more choices than n members (`enough-for-all`).
module CA38K.Bound where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (+-suc ; +-comm ; +-assoc ; ≤-refl ; ≤-trans ; ≤-more ; ≤-plus ; ≤-same)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (Ledger)
open import CA34H.Cliques using (names)
open import CA36D.Regions using (regions ; regions-of ; grow ; from-all ; beside ; with-own ; Grown ; grown)
open import CA37G.Packed using (members ; counted ; with-one ; choices ; meet-blocks)
open import CA37G.Turns using (choices-more)
open import CA37R.PartsRight using (in-regions)
open import CA35F.Solved using (solve-block)

private variable
  j n : Nat

private
  add-≤ : {a b c d : Nat} → a ≤ b → c ≤ d → a + c ≤ b + d
  add-≤ {a} {b} {c} {d} = ≤-plus a b c d

  covers : (k m : Nat) → k ≤ m → k + (m - k) ≡ m
  covers zero    m       _ = refl
  covers (suc k) zero    ()
  covers (suc k) (suc m) l = cong suc (covers k m l)

  size-++ : {A : Set} (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

------------------------------------------------------------------------
-- All regions together have at most as many choices of members as all blocks.

private
  choices-add : (a b : Nat) → choices {j} a + choices {j} b ≤ choices {j} (a + b)
  choices-add {j} zero    b = ≤-refl (choices {j} b)
  choices-add {j} (suc a) b = ≤-trans ((a + (C a + C a)) + C b) (a + (C a + (C a + C b))) ((a + b) + (C (a + b) + C (a + b)))
      (≤-same (trans (+-assoc a (C a + C a) (C b)) (cong (a +_) (+-assoc (C a) (C a) (C b)))))
      (add-≤ {a} {a + b} (≤-more a b) (add-≤ {C a} {C (a + b)} (subst (λ m → C a ≤ C m) (+-comm b a) (choices-more {Block j} meet-blocks b a)) (choices-add {j} a b)))
    where
    C = choices {j}

  in-all : List (List (Var n)) → Nat
  in-all []       = 0
  in-all (g ∷ gs) = size g + in-all gs

  together-fewer : (gs : List (List (Var n))) → in-regions {j} gs ≤ choices {j} (in-all gs)
  together-fewer         []       = tt
  together-fewer {j = j} (g ∷ gs) = ≤-trans (C (size g) + in-regions {j} gs) (C (size g) + C (in-all gs)) (C (size g + in-all gs))
      (add-≤ {C (size g)} {C (size g)} (≤-refl (C (size g))) (together-fewer {j = j} gs)) (choices-add {j} (size g) (in-all gs))
    where
    C = choices {j}

  all-names : {A : Set} (xs : Family A n) → size (names xs) ≡ n
  all-names {n = zero}  _        = refl
  all-names {n = suc n} (xs , _) = cong suc (all-names xs)

  module _ (t : Ledger n) where

    beside-has : (g : List (Var n)) (b : Bool) (r : Grown n) → in-all (with-own (beside g b r)) ≡ size g + in-all (with-own r)
    beside-has g true  (grown h hs) = trans (sym (+-assoc (size h) (size g) (in-all hs))) (trans (cong (_+ in-all hs) (+-comm (size h) (size g))) (+-assoc (size g) (size h) (in-all hs)))
    beside-has g false (grown h hs) = trans (cong (_+ in-all hs) (trans (size-++ h g) (+-comm (size h) (size g)))) (+-assoc (size g) (size h) (in-all hs))

    grow-has : (i : Var n) (gs : List (List (Var n))) → in-all (with-own (grow t i gs)) ≡ suc (in-all gs)
    grow-has i []       = refl
    grow-has i (g ∷ gs) = trans (beside-has g (from-all t i g) (grow t i gs)) (trans (cong (size g +_) (grow-has i gs)) (+-suc (size g) (in-all gs)))

    each-once : (ms : List (Var n)) → in-all (regions-of t ms) ≡ size ms
    each-once []       = refl
    each-once (i ∷ ms) = trans (grow-has i (regions-of t ms)) (cong suc (each-once ms))

no-dearer : {j n : Nat} (t : Ledger n) → in-regions {j} (regions t) ≤ choices {j} n
no-dearer {j} {n} t = subst (λ m → in-regions {j} (regions t) ≤ choices {j} m) (trans (each-once t (names (everyone n))) (all-names (everyone n))) (together-fewer {j = j} (regions t))

private
  size-with : {A : Set} (m : Maybe A) (ms : List A) → size (with-one m ms) ≤ suc (size ms)
  size-with nothing  ms = subst (size ms ≤_) (+-comm (size ms) 1) (≤-more (size ms) 1)
  size-with (just _) ms = ≤-refl (size ms)

  not-more-members : (as : Family (Block j) n) → size (members as) ≤ n
  not-more-members {n = zero}  _        = tt
  not-more-members {n = suc n} (as , a) = ≤-trans (size (members (as , a))) (suc (size (members as))) (suc n) (size-with (counted (solve-block a)) (members as)) (not-more-members as)

  choices-up : (k m : Nat) → k ≤ m → choices {j} k ≤ choices {j} m
  choices-up {j} k m l = subst (λ x → choices {j} k ≤ choices {j} x) (trans (+-comm (m - k) k) (covers k m l)) (choices-more {Block j} meet-blocks (m - k) k)

-- Direct counting leaves out a block that shows nothing.
enough-for-all : (as : Family (Block j) n) → choices {j} (size (members as)) ≤ choices {j} n
enough-for-all {j} {n} as = choices-up {j} (size (members as)) n (not-more-members as)
