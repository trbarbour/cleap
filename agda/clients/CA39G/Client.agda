{-# OPTIONS --safe --cubical-compatible #-}

module CA39G.Client where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (difference-covers; difference-least)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (≤-refl; ≤-trans; ≤-plus)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block; tuples)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits; highest; lowest; Ledger)
open import CA31P.Hints using (Hints)
open import CA32D.Many using (Choice)
open import CA32E.Apart using () renaming (Way to Hinting)
open import CA32E.Ready using (module Zeros)
open import CA36D.Client using (each-region)
open import CA36D.Regions using (regions)
open import CA37R.Parts using (direct; whole; begun)
open import CA37R.PartsRight using (Inside)
open import CA38D.Universe using (no-higher)
open import CA38R.First
open import CA38R.Fewer using (Within)
open import CA38R.Right using (sound; limits-inside)
open import CA38R.Handed using (handed-on; handed-safe)
open import CA36R.Right using (module For)
open import CA39G.Whole using (no-wider)

width : Limits → Nat
width p = highest p - lowest p

width-bound : (p q : Limits) → Within p q → width p ≤ width q
width-bound p q (l , h) = difference-least (highest p) (lowest p) (width q)
  (≤-trans (highest p) (highest q) (lowest p + width q) h
    (≤-trans (highest q) (lowest q + width q) (lowest p + width q)
      (difference-covers (highest q) (lowest q) (width q) (≤-refl (width q)))
      (≤-plus (lowest q) (lowest p) (width q) (width q) l (≤-refl (width q)))))

-- Within p q pairs lowest q ≤ lowest p with highest p ≤ highest q.
-- Apply width-bound to the same pair to compare widths.

module _ {j n : Nat} (which : {m : Nat} → Choice m) (as : Family (Block j) n) where

  private N = each tuples as

  regional : (t : Ledger n) (k : Limits) (g u : Nat) →
    let result = λ c → whole (direct g (begun which as N t (cut-limits c j k)))
    in Inside (result with-cap) u → Inside (result without) u → Within (result with-cap) (result without)
  regional t k g u = no-wider as (each-region which N t (regions t)) (lowest k)
    (cut with-cap j (highest k)) (highest k) g u (fst (no-higher j (highest k)))

  ledger : (t : Ledger n) (s : For.T.Sound j as t) (us : List (Val j)) (U : Lists (D.Some as) us)
    (k : Limits) → Inside k (size us) → (g : Nat) →
    Within (whole (handed-on which as with-cap t k g)) (whole (handed-on which as without t k g))
  ledger t s us U k i g = regional t k g (size us)
    (handed-safe which as t s us U k i with-cap g) (handed-safe which as t s us U k i without g)

  module _ (way : Hinting j) (tried : Hints n) (period : Maybe Nat)
           (us : List (Val j)) (U : Lists (D.Some as) us) (credit : Nat) where
    open Run which as N (Zeros.proved way as tried) period

    endpoints : Within (limits-at (run client-first with-cap credit)) (limits-at (run client-first without credit))
    endpoints = ledger (Client.its-ledger s) (sound which way as tried period us U credit) us U
      (Client.limits s) (limits-inside which way as tried period us U credit) (credit - size (Client.paid s))
      where s = ordinarily credit
