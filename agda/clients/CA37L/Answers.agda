{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37L, what answers do to the graph. An answer for a pair is written into both its cells, and one for a triple changes no pair. So each ledger that CA35S's client
-- reaches says the same in both cells. And an empty pair takes away the link between its two members, and no other one.

module CA37L.Answers where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; same)
open import CA30E.Orders using (at-each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31P.Hints using (Hints)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Ready using (with-zeros)
open import CA32P.Escape using (Order ; other-orders)
open import CA33D.Classes using (is-zero)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; plain ; wanted ; question ; worth ; bounds-of ; in-round ; one-then-tail)
open import CA34H.Cliques using (apart)
open import CA35K.Record using (store ; all-orders ; module Keep)
open import CA35S.Spent using (module Kept)
open import CA35S.Triples using (look-for)
open import CA36D.Client using (module Regional)
open import CA37L.Paths using (Both-ways)

private variable
  X : Set
  n : Nat

------------------------------------------------------------------------
-- 1. The high number of a cell after an answer

private
  at-changed : (f : X → X) (F : Family X n) (i j : Var n) → at (change f F i) j ≡ choose (same i j) (f (at F j)) (at F j)
  at-changed {n = suc n} f (F , x) (inl _) (inl _) = refl
  at-changed {n = suc n} f (F , x) (inl _) (inr j) = refl
  at-changed {n = suc n} f (F , x) (inr i) (inl _) = refl
  at-changed {n = suc n} f (F , x) (inr i) (inr j) = at-changed f F i j

  same-eq : (a b : Var n) → same a b ≡ true → a ≡ b
  same-eq {suc n} (inl _) (inl _) e = refl
  same-eq {suc n} (inl _) (inr _) ()
  same-eq {suc n} (inr _) (inl _) ()
  same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)

  -- Is this the cell of a and b, in this order?
  its-cell : (a b x y : Var n) → Bool
  its-cell a b x y = choose (same a x) (same b y) false

  high-changed : (f : Cell n → Cell n) (h : Nat → Nat) → ((c : Cell n) → high (f c) ≡ h (high c)) → (t : Ledger n) (a b x y : Var n) →
                 high (look (change-cell f t a b) x y) ≡ choose (its-cell a b x y) (h (high (look t x y))) (high (look t x y))
  high-changed f h e t a b x y = trans (cong (λ row → high (at row y)) (at-changed (λ row → change f row b) t a x)) (by (same a x))
    where
    by : (p : Bool) → high (at (choose p (change f (at t x) b) (at t x)) y) ≡ choose (choose p (same b y) false) (h (high (look t x y))) (high (look t x y))
    by true  = trans (cong high (at-changed f (at t x) b y)) (on (same b y))
      where
      on : (q : Bool) → high (choose q (f (at (at t x) y)) (at (at t x) y)) ≡ choose q (h (high (look t x y))) (high (look t x y))
      on true  = e (look t x y)
      on false = refl
    by false = refl

  alike : (p : Bool) {k : Nat} → choose p k k ≡ k
  alike true  = refl
  alike false = refl

high-triple : (t : Ledger n) (a b c : Var n) (v : Nat) (x y : Var n) → high (look (triple-solved t a b c v) x y) ≡ high (look t x y)
high-triple t a b c v x y = trans (high-changed _ (λ h → h) (λ _ → refl) t b c x y) (alike (its-cell b c x y))

high-pair : (t : Ledger n) (a b : Var n) (v : Nat) (x y : Var n) → high (look (pair-solved t a b v) x y) ≡ choose (its-cell b a x y) v (choose (its-cell a b x y) v (high (look t x y)))
high-pair t a b v x y = trans (high-changed _ (λ _ → v) (λ _ → refl) _ b a x y) (cong (choose (its-cell b a x y) v) (high-changed _ (λ _ → v) (λ _ → refl) t a b x y))

------------------------------------------------------------------------
-- 2. Both cells say the same.

-- Of the high numbers
Even : Ledger n → Set
Even {n} t = (x y : Var n) → high (look t x y) ≡ high (look t y x)

even-both : (t : Ledger n) → Even t → Both-ways t
even-both t e x y = cong is-zero (e x y)

even-triple : (t : Ledger n) (a b c : Var n) (v : Nat) → Even t → Even (triple-solved t a b c v)
even-triple t a b c v e x y = trans (high-triple t a b c v x y) (trans (e x y) (sym (high-triple t a b c v y x)))

even-pair : (t : Ledger n) (a b : Var n) (v : Nat) → Even t → Even (pair-solved t a b v)
even-pair t a b v e x y = trans (high-pair t a b v x y) (trans (by (same a x) (same a y) (same b x) (same b y)) (trans (cong (λ h → choose (its-cell b a y x) v (choose (its-cell a b y x) v h)) (e x y)) (sym (high-pair t a b v y x))))
  where
  h = high (look t x y)
  by : (p q r s : Bool) → choose (choose r q false) v (choose (choose p s false) v h) ≡ choose (choose s p false) v (choose (choose q r false) v h)
  by true  true  true  true  = refl
  by true  true  true  false = refl
  by true  true  false true  = refl
  by true  true  false false = refl
  by true  false true  true  = refl
  by true  false true  false = refl
  by true  false false true  = refl
  by true  false false false = refl
  by false true  true  true  = refl
  by false true  true  false = refl
  by false true  false true  = refl
  by false true  false false = refl
  by false false true  true  = refl
  by false false true  false = refl
  by false false false true  = refl
  by false false false false = refl

even-fresh : (ns : Family Nat n) → Even (fresh ns)
even-fresh ns x y = trans (it x y) (trans (turned (at ns x) (at ns y)) (sym (it y x)))
  where
  it : (x y : Var _) → high (look (fresh ns) x y) ≡ smaller (at ns x) (at ns y)
  it x y = trans (cong (λ row → high (at row y)) (at-each (λ x → each (λ y → cell 0 (smaller x y) []) ns) ns x)) (cong high (at-each (λ y → cell 0 (smaller (at ns x) y) []) ns y))
  turned : (a b : Nat) → smaller a b ≡ smaller b a
  turned zero    zero    = refl
  turned zero    (suc b) = refl
  turned (suc a) zero    = refl
  turned (suc a) (suc b) = trans (out a b) (trans (cong suc (turned a b)) (sym (out b a)))
    where
    out : (a b : Nat) → smaller (suc a) (suc b) ≡ suc (smaller a b)
    out a b = by (a ≤ᵇ b)
      where
      by : (d : Bool) → choose d (suc a) (suc b) ≡ suc (choose d a b)
      by true  = refl
      by false = refl

even-zeros : (zs : Hints n) (t : Ledger n) → Even t → Even (with-zeros zs t)
even-zeros []             t e = e
even-zeros ((a , b) ∷ zs) t e = even-zeros zs (pair-solved t a b 0) (even-pair t a b 0 e)

------------------------------------------------------------------------
-- 3. Every ledger of CA35S's client, and so of CA36D's

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Solve meet number xs ns using (solved)
  open Keep all-orders meet number xs ns using (keep)

  private
    even-solved : (t : Ledger n) (q : Question n) → Even t → Even (solved t q)
    even-solved t (pair a b)     = even-pair t a b _
    even-solved t (triple a b c) = even-triple t a b c _

    even-store : (t : Ledger n) (v : Nat) (os : List (Order n)) → Even t → Even (store t v os)
    even-store t v []                 e = e
    even-store t v ((a , b , c) ∷ os) e = even-store (triple-solved t a b c v) v os (even-triple t a b c v e)

    even-keep : (t : Known n) (q : Asked n) → Even (ledger t) → Even (ledger (keep t q))
    even-keep t (plain (pair a b))     = even-pair (ledger t) a b _
    even-keep t (plain (triple a b c)) = even-store (ledger t) _ ((a , b , c) ∷ other-orders a b c)
    even-keep t (wanted _ _ a b c)     = even-triple (ledger t) a b c _

  module _ (which : {m : Nat} → Choice m) (group : Nat) (steps : List Step) (period : Maybe Nat) where
    open Regional which group meet number xs ns steps period hiding (keep)

    even-after : (zs : Hints n) (b a : Nat) → Even (its-ledger (fst (spend a (opening zs b))))
    even-after zs b a = Kept.spend-keeps (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period learn keep (look-for ns)
      Good (λ _ _ e → e) (λ t _ q _ e → subst Even (sym (learns meet number xs ns t q)) (even-solved (ledger t) (question q) e)) (λ t _ q _ → even-keep t q) a (opening zs b)
      (Keeps.next-keeps (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period Good (λ _ _ e → e) steps first (bounds-of which group ns first) (even-zeros zs (fresh ns) (even-fresh ns)))
      where
      first : Known n
      first = known (with-zeros zs (fresh ns)) 0 0
      Good : Known n → Limits → Set
      Good t _ = Even (ledger t)

    both-ways-after : (zs : Hints n) (b a : Nat) → Both-ways (its-ledger (fst (spend a (opening zs b))))
    both-ways-after zs b a = even-both (its-ledger (fst (spend a (opening zs b)))) (even-after zs b a)

------------------------------------------------------------------------
-- 4. An empty pair

-- What was apart still is, and nothing else is but these two.
record New (t u : Ledger n) (a b : Var n) : Set where
  constructor new
  field
    still    : (x y : Var n) → apart t x y ≡ true → apart u x y ≡ true
    only-two : (x y : Var n) → apart u x y ≡ true → (apart t x y ≡ true) ⊎ (((x ≡ a) × (y ≡ b)) ⊎ ((x ≡ b) × (y ≡ a)))
    now      : (apart u a b ≡ true) × (apart u b a ≡ true)
open New public

private
  same-self : (a : Var n) → same a a ≡ true
  same-self {suc n} (inl _) = refl
  same-self {suc n} (inr a) = same-self a

empty-pair : (t : Ledger n) (a b : Var n) → New t (pair-solved t a b 0) a b
empty-pair {n} t a b = new as-it-was those-two (at-a-b , at-b-a)
  where
  its : (x y : Var n) → apart (pair-solved t a b 0) x y ≡ is-zero (choose (its-cell b a x y) 0 (choose (its-cell a b x y) 0 (high (look t x y))))
  its x y = cong is-zero (high-pair t a b 0 x y)

  as-it-was : (x y : Var n) → apart t x y ≡ true → apart (pair-solved t a b 0) x y ≡ true
  as-it-was x y e = trans (its x y) (by (its-cell b a x y) (its-cell a b x y))
    where
    by : (p q : Bool) → is-zero (choose p 0 (choose q 0 (high (look t x y)))) ≡ true
    by true  q     = refl
    by false true  = refl
    by false false = e

  those-two : (x y : Var n) → apart (pair-solved t a b 0) x y ≡ true → (apart t x y ≡ true) ⊎ (((x ≡ a) × (y ≡ b)) ⊎ ((x ≡ b) × (y ≡ a)))
  those-two x y e = by (same b x) (same a y) (same a x) (same b y) refl refl refl refl (trans (sym (its x y)) e)
    where
    by : (p q r s : Bool) → same b x ≡ p → same a y ≡ q → same a x ≡ r → same b y ≡ s →
         is-zero (choose (choose p q false) 0 (choose (choose r s false) 0 (high (look t x y)))) ≡ true → (apart t x y ≡ true) ⊎ (((x ≡ a) × (y ≡ b)) ⊎ ((x ≡ b) × (y ≡ a)))
    by true  true  _     _     d f _ _ _ = inr (inr (sym (same-eq b x d) , sym (same-eq a y f)))
    by _     _     true  true  _ _ d f _ = inr (inl (sym (same-eq a x d) , sym (same-eq b y f)))
    by true  false true  false _ _ _ _ h = inl h
    by true  false false _     _ _ _ _ h = inl h
    by false _     true  false _ _ _ _ h = inl h
    by false _     false _     _ _ _ _ h = inl h

  at-b-a : apart (pair-solved t a b 0) b a ≡ true
  at-b-a = trans (its b a) (by (same b b) (same a a) (same-self b) (same-self a))
    where
    by : (p q : Bool) → p ≡ true → q ≡ true → is-zero (choose (choose p q false) 0 (choose (its-cell a b b a) 0 (high (look t b a)))) ≡ true
    by true true _ _ = refl
    by true false _ ()
    by false _ ()

  at-a-b : apart (pair-solved t a b 0) a b ≡ true
  at-a-b = trans (its a b) (by (its-cell b a a b) (same a a) (same b b) (same-self a) (same-self b))
    where
    by : (o p q : Bool) → p ≡ true → q ≡ true → is-zero (choose o 0 (choose (choose p q false) 0 (high (look t a b)))) ≡ true
    by true  _     _     _ _ = refl
    by false true  true  _ _ = refl
    by false true  false _ ()
    by false false _     ()
