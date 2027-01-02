{-# OPTIONS --safe --cubical-compatible #-}

module CA39G.Whole where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose; smaller; smaller-fits; _≤ᵇ_; tested; test-true; Means)
open import CA23F.Numbers using (≤-refl; ≤-trans; ≤-same)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Limits; from-to; lowest; highest; larger)
open import CA31E.Resume using (meets)
open import CA31R.Client using (narrower)
open import CA37R.Parts
open import CA37R.PartsRight using (Inside)
open import CA38R.Fewer using (Within)
open import CA39G.One
open import CA39G.Regions

private variable
  j n : Nat

merge : (k l p q : Limits) → Rel k l → Rel p q → Rel (narrower k p) (narrower l q)
merge (from-to a b) (from-to c d) (from-to e f) (from-to i h) (r , s) (t , u) =
  trans (cong (λ x → larger x e) r) (cong (larger c) t) , mins b d f h s u

met : (k : Limits) → meets k ≡ true → highest k ≤ lowest k
met k e = subst (Means (highest k) (lowest k)) e (tested (highest k) (lowest k))

not-met : (k : Limits) → meets k ≡ false → Under (highest k) (lowest k)
not-met k e m = no (trans (sym (test-true (highest k) (lowest k) m)) e)
  where
  no : true ≡ false → ⊥
  no ()

-- The other regions' lower endpoints are never below the raw ledger lows.
room : (l a : Nat) (ps : List (Part j)) → meets (whole (seen (from-to l a) ps)) ≡ false →
  Under a (lowest (together ps))
room l a ps e m = not-met k e (≤-trans (highest k) a (lowest k)
  (fst (smaller-fits a (highest (together ps)) (highest k) (≤-refl (highest k))))
  (≤-trans a (lowest (together ps)) (lowest k) m (snd (both l (lowest (together ps))))))
  where k = whole (seen (from-to l a) ps)

run-open : (k : Count j) (g : Nat) → meets (whole k) ≡ false →
  whole (direct g k) ≡ narrower (whole k) (together (pay g (parts k)))
run-open k g h rewrite h = refl

run-met : (k : Count j) (g : Nat) → meets (whole k) ≡ true → whole (direct g k) ≡ whole k
run-met k g h rewrite h = refl

closed : (p q : Limits) (u : Nat) → highest p ≤ lowest p → Inside p u → Inside q u → Within p q
closed p q u m (a , b) (c , d) =
  ≤-trans (lowest q) u (lowest p) c (≤-trans u (highest p) (lowest p) b m) ,
  ≤-trans (highest p) u (highest q) (≤-trans (highest p) (lowest p) u m a) d

-- State the comparison before substituting a potentially large client expression.
finish : (p q : Count j) (g u : Nat) →
  (meets (whole p) ≡ false → Rel (whole p) (whole q) ×
    Rel (together (pay g (parts p))) (together (pay g (parts q)))) →
  Inside (whole (direct g p)) u → Inside (whole (direct g q)) u →
  Within (whole (direct g p)) (whole (direct g q))
finish p q g u aligned a b = go (meets (whole p)) refl
  where
  go : (z : Bool) → meets (whole p) ≡ z → Within (whole (direct g p)) (whole (direct g q))
  go true e = closed (whole (direct g p)) (whole (direct g q)) u
    (subst (λ k → highest k ≤ lowest k) (sym (run-met p g e)) (met (whole p) e)) a b
  go false e = ≤-same (sym (fst r)) , snd r
    where
    h = aligned e
    open-q : meets (whole q) ≡ false
    open-q with meets (whole q) in f
    ... | false = refl
    ... | true = ⊥-elim (not-met (whole p) e (≤-trans (highest (whole p)) (highest (whole q)) (lowest (whole p))
      (snd (fst h)) (subst (highest (whole q) ≤_) (sym (fst (fst h))) (met (whole q) f))))
    r : Rel (whole (direct g p)) (whole (direct g q))
    r rewrite run-open p g e | run-open q g open-q =
      merge (whole p) (whole q) (together (pay g (parts p))) (together (pay g (parts q))) (fst h) (snd h)

module _ (as : Family (Block j) n) (gs : Entries n) (l : Nat) where

  start : Nat → Count j
  start a = seen (from-to l a) (opened as (from-to l a) (from-to 0 0) gs)

  no-wider : (a b g u : Nat) → a ≤ b → Inside (whole (direct g (start a))) u →
    Inside (whole (direct g (start b))) u → Within (whole (direct g (start a))) (whole (direct g (start b)))
  no-wider a b g u le = finish (start a) (start b) g u aligned
    where
    p = start a
    q = start b
    aligned : meets (whole p) ≡ false → Rel (whole p) (whole q) ×
      Rel (together (pay g (parts p))) (together (pay g (parts q)))
    aligned e = let r = compare as l a b le (from-to 0 0) gs g (room l a (parts p) e)
      in merge (from-to l a) (from-to l b) (together (parts p)) (together (parts q)) (refl , le) (fst r) , snd r
