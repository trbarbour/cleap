{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E, the theorems for any members that each show finitely many things, as in CA29D,
-- and then for CA27F's blocks.
module CA30E.OfBlocks where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA13D.Arithmetic using (smaller-greatest)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA23S.Lists using (no-longer)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing ; as-long)
open import CA29D.Exact using (module General ; listing-as)
open import CA29D.Forest using (Family ; Forest ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Best
open import CA30E.Grow
open import CA30E.Orders
open import CA30E.Plan
open import CA30E.Right

module Limits {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open General d Shows listed meet meet-exact number number-right using (Some ; some-at) renaming (between to union-between)
  open Sums meet number
  open Choice meet number

  private
    variable
      n : Nat

    counted : (x : X) → size (fst (listed x)) ≡ number x
    counted x = number-right x (fst (listed x)) (snd (listed x))

    -- Taking less off leaves no less.
    less-off : (s a b : Nat) → a ≤ b → (s - b) ≤ (s - a)
    less-off s       zero    zero    l = ≤-refl s
    less-off zero    zero    (suc b) l = tt
    less-off (suc s) zero    (suc b) l = ≤-suc (s - b) s (less-off s zero b tt)
    less-off zero    (suc a) (suc b) l = tt
    less-off (suc s) (suc a) (suc b) l = less-off s a b l

  meet-symmetric : (x y : X) → number (meet x y) ≡ number (meet y x)
  meet-symmetric x y = trans (sym (counted (meet x y))) (trans (as-long d (fst (listed (meet x y))) (fst (listed (meet y x))) (snd (listed (meet x y))) (snd (listed (meet y x))) (λ a → turn x y a , turn y x a)) (counted (meet y x)))
    where
    turn : (x y : X) (a : A) → Shows (meet x y) a → Shows (meet y x) a
    turn x y a m = let p , q = fst (meet-exact x y a) m in snd (meet-exact y x a) (q , p)

  meet-first : (x y : X) → number (meet x y) ≤ number x
  meet-first x y = subst (_≤ number x) (counted (meet x y)) (subst (size (fst L) ≤_) (counted x)
      (no-longer (fst L) (fst (listed x)) (fst (snd L)) λ a m → snd (snd (snd (listed x)) a) (fst (fst (meet-exact x y a) (fst (snd (snd L) a) m)))))
    where L = listed (meet x y)

  -- In another order, the same things are shown.
  some-in-order : (P : Plan 0 n) (xs : Family X n) (a : A) → Some (in-order P xs) a ⇔ Some xs a
  some-in-order P xs a =
      (λ s → let v , p = fst (some-at (in-order P xs) a) s in snd (some-at xs a) (name P v , subst (λ x → Shows x a) (at-in-order P xs v) p))
    , λ s → let i , p = fst (some-at xs a) s in snd (some-at (in-order P xs) a) (position P i , subst (λ x → Shows x a) (sym (trans (at-in-order P xs (position P i)) (cong (at xs) (name-position P i)))) p)

  private
    edges-of : {m : Nat} (xs : Family X n) (F : Forest m) (ys : Family X m) (ps : Family (Var n) m) → ((v : Var m) → at ys v ≡ at xs (at ps v)) → edges F ys ≡ parts (prices (shared xs) F ps)
    edges-of {m = zero}  xs _       _        _        h = refl
    edges-of {m = suc m} xs (F , o) (ys , y) (ps , p) h = both (edges-of xs F ys ps (λ v → h (inr v))) (by o)
      where
      both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
      both refl refl = refl
      by : (o : Maybe (Var m)) → with-parent o ys y ≡ weight-to (shared xs) o ps p
      by nothing  = refl
      by (just i) = trans (cong (λ x → number (meet x y)) (h (inr i))) (cong (λ x → number (meet (at xs (at ps i)) x)) (h (inl tt)))

    numbers-of : (xs : Family X n) → parts (each number xs) ≡ singles xs
    numbers-of {zero}  _        = refl
    numbers-of {suc n} (xs , x) = cong (_+ number x) (numbers-of xs)

  plan-edges : (P : Plan 0 n) (xs : Family X n) → edges (forest-of P) (in-order P xs) ≡ weight-of (shared xs) P
  plan-edges P xs = edges-of xs (forest-of P) (in-order P xs) (in-order P (everyone _)) (at-in-order P xs)

  module _ (allowed : Nat) (xs : Family X n) where
    private
      ns = each number xs
      es = between (at-most-both ns) (named n)
      symmetric : (a b : Var n) → shared xs a b ≡ shared xs b a
      symmetric a b = meet-symmetric (at xs a) (at xs b)
      sound = all-sound (shared xs) symmetric (at-most-both ns) λ a b →
        smaller-greatest (at ns a) (at ns b) (shared xs a b) (subst (shared xs a b ≤_) (sym (at-each number xs a)) (meet-first (at xs a) (at xs b)))
          (subst (shared xs a b ≤_) (sym (at-each number xs b)) (subst (_≤ number (at xs b)) (symmetric b a) (meet-first (at xs b) (at xs a))))
      G = chosen allowed ns xs

    -- The limit is CA29D's for the plan that was chosen.
    limit-is : limit allowed xs ≡ at-most (forest-of (plan G)) (in-order (plan G) xs)
    limit-is = trans (cong (_- parts (weights G)) (trans (numbers-of xs) (sym (singles-in-order meet number (plan G) xs))))
      (cong (singles (in-order (plan G) xs) -_) (trans (cong parts (fst (weights-right (shared xs) symmetric allowed es sound))) (sym (plan-edges (plan G) xs))))

    -- It is never too low, however few pairs may be solved.
    limit-safe : (us : List A) → Listing d (Some xs) us → size us ≤ limit allowed xs
    limit-safe us U = subst (size us ≤_) (sym limit-is) (snd (union-between (forest-of (plan G)) (in-order (plan G) xs) us
      (listing-as d us (λ a → snd (some-in-order (plan G) xs a) , fst (some-in-order (plan G) xs a)) U)))

    -- With the test, no order and no forest gives a lower one.
    limit-least : heaviest G ≡ true → (Q : Plan 0 n) → limit allowed xs ≤ at-most (forest-of Q) (in-order Q xs)
    limit-least yes Q = subst (limit allowed xs ≤_) (cong (_- edges (forest-of Q) (in-order Q xs)) (trans (numbers-of xs) (sym (singles-in-order meet number Q xs))))
      (less-off (parts ns) (edges (forest-of Q) (in-order Q xs)) (parts (weights G)) (subst (_≤ parts (weights G)) (sym (plan-edges Q xs)) (greatest (shared xs) symmetric allowed es sound yes Q)))

-- CA27F's blocks. All select the same number of names, so that their tuples are aligned.
module OfBlocks {j : Nat} = Limits (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

module _ {j n : Nat} (allowed : Nat) (as : Family (Block j) n) where
  open Blocks {j}

  union-within : (us : List (Val j)) → Lists (D.Some as) us → size us ≤ limit allowed as
  union-within = OfBlocks.limit-safe allowed as

  lowest-limit : heaviest (chosen allowed (each tuples as) as) ≡ true → (Q : Plan 0 n) → limit allowed as ≤ Sums.at-most joint tuples (forest-of Q) (in-order Q as)
  lowest-limit = OfBlocks.limit-least allowed as

-- Singles and pairs don't depend on the order either.
module _ {j n : Nat} (P : Plan 0 n) (as : Family (Block j) n) where
  open Sums {Block j} joint tuples

  same-tuples : (v : Val j) → D.Some (in-order P as) v ⇔ D.Some as v
  same-tuples = OfBlocks.some-in-order P as

  same-singles : singles (in-order P as) ≡ singles as
  same-singles = singles-in-order joint tuples P as

  same-pairs : pairs (in-order P as) ≡ pairs as
  same-pairs = pairs-in-order joint tuples OfBlocks.meet-symmetric P as

  same-lower : at-least (in-order P as) ≡ at-least as
  same-lower = trans (cong (_- pairs (in-order P as)) same-singles) (cong (singles as -_) same-pairs)
