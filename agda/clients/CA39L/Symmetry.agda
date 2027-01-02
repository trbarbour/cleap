{-# OPTIONS --safe --cubical-compatible #-}

module CA39L.Symmetry where

open import Kics.Base
open import Kics.Bag using (cong; sym; trans)
open import CA13D.Arithmetic using (choose; smaller)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family; at)
open import CA30E.Grow using (same; each)
open import CA30E.Orders using (at-each)
open import CA30R.Ledger
open import CA30R.Spend using (Question; pair; triple; module Solve)
open import CA31P.Hints using (Hints)
open import CA32E.Ready using (with-zeros)
open import CA33D.Classes using (is-zero)
open import CA34H.Cliques using (apart)
open import CA39L.Order using (Sym)

private variable
  n : Nat
  X : Set

changed : (f : X → X) (xs : Family X n) (a i : Var n) →
  at (change f xs a) i ≡ choose (same a i) (f (at xs i)) (at xs i)
changed {n = suc n} f (xs , x) (inl _) (inl _) = refl
changed {n = suc n} f (xs , x) (inl _) (inr _) = refl
changed {n = suc n} f (xs , x) (inr _) (inl _) = refl
changed {n = suc n} f (xs , x) (inr a) (inr i) = changed f xs a i

module _ (f : Cell n → Cell n) (t : Ledger n) (a b i j : Var n) where
  effect : look (change-cell f t a b) i j ≡
    choose (same a i && same b j) (f (look t i j)) (look t i j)
  effect = trans (cong (λ row → at row j) (changed (λ row → change f row b) t a i)) (by (same a i))
    where
    by : (m : Bool) → at (choose m (change f (at t i) b) (at t i)) j ≡
      choose (m && same b j) (f (look t i j)) (look t i j)
    by true = changed f (at t i) b j
    by false = refl

module _ (v : Nat) where
  private
    put : Cell n → Cell n
    put c = cell v v (thirds c)

    update : (t : Ledger n) (a b i j : Var n) → apart (change-cell put t a b) i j ≡
      choose (same a i && same b j) (is-zero v) (apart t i j)
    update t a b i j = trans (cong (λ c → is-zero (high c)) (effect put t a b i j)) (by (same a i && same b j))
      where
      by : (x : Bool) → is-zero (high (choose x (put (look t i j)) (look t i j))) ≡ choose x (is-zero v) (apart t i j)
      by true = refl
      by false = refl

    write : (a b c d z : Bool) → Bool
    write a b c d z = choose (a && b) (is-zero v) (choose (c && d) (is-zero v) z)

    flip : (a b c d z : Bool) → write a b c d z ≡ write d c b a z
    flip true true true true z = refl
    flip true true true false z = refl
    flip true true false d z with d
    ... | true = refl
    ... | false = refl
    flip true false c d z with c | d
    ... | true | true = refl
    ... | true | false = refl
    ... | false | true = refl
    ... | false | false = refl
    flip false b c d z with b | c | d
    ... | true | true | true = refl
    ... | true | true | false = refl
    ... | true | false | true = refl
    ... | true | false | false = refl
    ... | false | true | true = refl
    ... | false | true | false = refl
    ... | false | false | true = refl
    ... | false | false | false = refl

  pair-keeps : (t : Ledger n) (a b : Var n) → Sym t → Sym (pair-solved t a b v)
  pair-keeps t a b s i j = trans (both i j)
    (trans (flip (same b i) (same a j) (same a i) (same b j) (apart t i j))
      (trans (cong (write (same b j) (same a i) (same a j) (same b i)) (s i j)) (sym (both j i))))
    where
    both : (i j : Var _) → apart (pair-solved t a b v) i j ≡
      write (same b i) (same a j) (same a i) (same b j) (apart t i j)
    both i j = trans (update (change-cell put t a b) b a i j)
      (cong (choose (same b i && same a j) (is-zero v)) (update t a b i j))

  triple-keeps : (t : Ledger n) (a b c : Var n) → Sym t → Sym (triple-solved t a b c v)
  triple-keeps t a b c s i j = trans (keep i j) (trans (s i j) (sym (keep j i)))
    where
    f = λ r → cell (low r) (high r) ((a , v) ∷ thirds r)
    keep : (i j : Var _) → apart (triple-solved t a b c v) i j ≡ apart t i j
    keep i j = trans (cong (λ r → is-zero (high r)) (effect f t b c i j)) (by (same b i && same c j))
      where
      by : (x : Bool) → is-zero (high (choose x (f (look t i j)) (look t i j))) ≡ apart t i j
      by true = refl
      by false = refl

initial : (ns : Family Nat n) → Sym (fresh ns)
initial ns i j = trans (seen i j) (trans (swap (at ns i) (at ns j)) (sym (seen j i)))
  where
  swap : (a b : Nat) → is-zero (smaller a b) ≡ is-zero (smaller b a)
  swap zero zero = refl
  swap zero (suc b) = refl
  swap (suc a) zero = refl
  swap (suc a) (suc b) = both a b
    where
    open import CA13D.Arithmetic using (_≤ᵇ_)
    both : (a b : Nat) → is-zero (smaller (suc a) (suc b)) ≡ is-zero (smaller (suc b) (suc a))
    both a b with a ≤ᵇ b | b ≤ᵇ a
    ... | true | true = refl
    ... | true | false = refl
    ... | false | true = refl
    ... | false | false = refl
  seen : (i j : Var _) → apart (fresh ns) i j ≡ is-zero (smaller (at ns i) (at ns j))
  seen i j = cong (λ r → is-zero (high r)) (trans (cong (λ row → at row j)
    (at-each (λ x → each (λ y → cell 0 (smaller x y) []) ns) ns i))
    (at-each (λ y → cell 0 (smaller (at ns i) y) []) ns j))

zeros : (zs : Hints n) (t : Ledger n) → Sym t → Sym (with-zeros zs t)
zeros [] t s = s
zeros ((a , b) ∷ zs) t s = zeros zs (pair-solved t a b 0) (pair-keeps 0 t a b s)

solve : (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n)
  (t : Ledger n) (q : Question n) → Sym t → Sym (Solve.solved meet number xs ns t q)
solve meet number xs ns t (pair a b) = pair-keeps (number (meet (at xs a) (at xs b))) t a b
solve meet number xs ns t (triple a b c) = triple-keeps (number (meet (meet (at xs a) (at xs b)) (at xs c))) t a b c
