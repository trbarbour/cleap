{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37P, what the till's replies are, for all numbers, answers, budgets and fuels.
--
-- * The arguments are those that the generated source programs give to `bundle` (`with-fee-is`, `maybe-fee-is`).
-- * Every way gives CA34A's loops for the number that is due: rows, order, repetitions and status.
-- * As long as the fee is open, the reply is the source program's (`open-is`).
-- * So whoever applies the answer about the fee first (`early`) gets what the search with all answers gives (`early-is-late`).
module CA37P.Laws where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime hiding (run)
open import Kics.Types
import Kics.Supplies
open import Kics.Supplies using (Below ; own ; below-left ; siblings)
open import Link.States using (decided-other)
open import Search.Programs using (numᴸ)
open import CA19F.Package using (tree ; Package)
open import CA19F.Queries using (bundle-offer)
open import CA28O.Preset using (tree-after)
open import CA28O.PresetRight using (same-search)
open import CA33B.Draws using (rest-kept)
open import CA35A.Settling using (package-of)
open import CA34A.Asked using (expected ; loops≡) renaming (Said to Answers)
open import CA34A.Bundle using (x-at ; y-at ; z-at ; searched ; tree-at)
open import CA34Q.Mapped using (numbers ; derived-names ; derived)
open import CA36P.Caller using (number)
import CA36P.Caller as Before
open import CA36P.Right using (after-right)
open import CA37P.Order using (with-feeᴸ ; maybe-feeᴸ)
open import CA37P.Right using (settled-right ; tested)
open import CA37P.Route
open import CA37P.Till

-- The source programs' own trees
with-fee-tree maybe-fee-tree : (r : Supply) (b p e c : Nat) → Tree (Nat × Nat)
with-fee-tree  r b p e c = observePair (with-feeᴸ r (numᴸ b) (numᴸ p) (numᴸ e) (numᴸ c))
maybe-fee-tree r b p e c = observePair (maybe-feeᴸ r (numᴸ b) (numᴸ p) (numᴸ e) (numᴸ c))

with-fee-is : (r : Supply) (b p e c : Nat) → tree bundle-offer (left r) (with-due b (fee-added r p e) c) ≡ with-fee-tree r b p e c
with-fee-is r b p e c = refl

maybe-fee-is : (r : Supply) (b p e c : Nat) → tree bundle-offer (left (right r)) (with-due b (fee-maybe r p e) c) ≡ maybe-fee-tree r b p e c
maybe-fee-is r b p e c = refl

module _ (k m b c : Nat) (l : Answers) where

  typed-right : (s : Supply) (t : Nat) → typed k m b c l s t ≡ expected l b t c m
  typed-right s t = trans (after-right k m bundle-offer s (numbers b t c) (number (t , refl)) (derived-names s b t c l)) (derived l b t c m s)

  module _ (r : Supply) (p e : Nat) where

    added-is : added k m b c l r p e ≡ search m (derived-names (left r) b (p + e) c l) (with-fee-tree r b p e c)
    added-is = after-right k m bundle-offer (left r) (with-due b (fee-added r p e) c) (number (p + e , plus-right (left (left (right (right r)))) p e)) (derived-names (left r) b (p + e) c l)

    added-right : added k m b c l r p e ≡ expected l b (p + e) c m
    added-right = trans added-is (trans (cong (λ a → search m (derived-names (left r) b (p + e) c l) (tree bundle-offer (left r) (with-due b a c)))
      (plus-right (left (left (right (right r)))) p e)) (derived l b (p + e) c m (left r)))

    late-is : (f : Bool) → late k m b c l r p e f ≡ search m (all-answers k m b c l r p e f) (maybe-fee-tree r b p e c)
    late-is f = settled-right k m bundle-offer (left (right r)) (with-due b (fee-maybe r p e) c) (all-answers k m b c l r p e f) (settles k m b c l r p e f)

    -- The answer about the fee is about no draw, and settles the amount.
    late-right : (f : Bool) → late k m b c l r p e f ≡ expected l b (due f p e) c m
    late-right f = trans (late-is f) (trans (same-search δ m (maybe-fee-tree r b p e c)) (trans (cong (search m []) same-tree) (trans (sym (same-search δ m (tree-at s b t c)))
        (trans (searched s b t c m δ) (trans (loops≡ t m (rest-kept b (x-at s) ε δ (kept (false ∷ false ∷ []))) (λ x → rest-kept x (y-at s) ε δ (kept (false ∷ false ∷ true ∷ [])))
          (rest-kept c (z-at s) ε δ (kept (false ∷ false ∷ true ∷ true ∷ [])))) (trans (sym (searched s b t c m ε)) (derived l b t c m s)))))))
      where
      s = left (right r)
      t = due f p e
      ε = derived-names s b t c l
      δ = all-answers k m b c l r p e f
      kept : (q : List Bool) (i : ID) → Below (q ++ s) i → decided i δ ≡ decided i ε
      kept q i h = decided-other i (left r) f ε λ { refl → siblings r (own (left r)) (below-left (right r) (Kics.Supplies.within q s i h)) }
      same-tree : tree-after δ (maybe-fee-tree r b p e c) ≡ tree-after δ (tree-at s b t c)
      same-tree = tested δ (Package.program P) (Package.owed P) s (with-due b (fee-maybe r p e) c) t (fee-settled r p e f ε)
        where P = package-of bundle-offer tt

    -- While the fee is open the reply is that of the source program too, by the fallback.
    open-is : open-fee k m b c l r p e ≡ search m (derived-names (left (right r)) b p c l) (maybe-fee-tree r b p e c)
    open-is = after-right k m bundle-offer (left (right r)) (with-due b (fee-maybe r p e) c) Before.computed (derived-names (left (right r)) b p c l)

    early-is-late : (f : Bool) → early k m b c l r p e f ≡ late k m b c l r p e f
    early-is-late f = trans (typed-right (left (right r)) (due f p e)) (sym (late-right f))
