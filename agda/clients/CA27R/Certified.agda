{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27R, the choice for generated programs, for numbers that are variables. The caller gives numbers
-- without choices. `barren` shows what a right forecast doesn't say: the shared draws come first,
-- and still each success has a record of its own, for every number, fuel and decisions.
module CA27R.Certified where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Kics.Types
open import Kics.Examples using (_+ᴸ_ ; upToᴸ)
open import Link.Read using (insideᴺ)
open import Meaning.Demand using (∅ ; _▸_ ; nat)
open import Search.Programs using (numᴸ)
open import CA10F.Workload using (triangleᴱ ; triangleᴸ)
open import CA21N.Programs using (capturedᴱ ; capturedᴸ)
open import CA21N.Split using (observed-key)
open import CA26M.Certified using (on-numbers ; one-number ; num-flat ; top-inside ; upTo-flat ; upTo-led ; inside-top ; captured-foreseen ; early-foreseen ; triangle-foreseen)
open import CA26M.Count using (records ; no-reuse)
open import CA26M.Forecast using (Forecast ; shared-first ; shared-only ; unknown ; Foreseen ; all-still)
open import CA26M.Order using (Flat ; Led ; tops)
open import CA26M.Programs using (earlyᴱ ; earlyᴸ ; lateᴱ)
open import CA26N.Scoped using (times ; successes)
open import CA27R.Bound
open import CA27R.Choice
open import CA27R.Programs

------------------------------------------------------------------------
-- What is chosen, for each way to take `unknown`

made-for : (p : Product) → Product × (Product × (Product × (Product × Product)))
made-for p = at capturedᴱ , at earlyᴱ , at barrenᴱ , at triangleᴱ , at lateᴱ
  where
  at : _ → Product
  at e = Chosen.choice-made (where-it-pays p) e (all-still ∅ (∅ ▸ nat))

choices : (p : Product) → made-for p ≡ (limited , limited , limited , ordinary , p)
choices p = refl

-- `triangle` has no draw after the shared ones, so nothing is made for it.
none-for-triangle : (l n : Nat) (δ : Decisions) (x : Pairᴸ) → entries (Chosen.choice-made (where-it-pays ordinary) triangleᴱ (all-still ∅ (∅ ▸ nat))) l n δ (fst (fields x)) (snd (fields x)) ≡ 0
none-for-triangle l n δ x = refl

------------------------------------------------------------------------
-- The bound for the programs, for each number, allowance, fuel, decisions and either product

barren-foreseen : (s : Supply) (n : Nat) → Foreseen (barrenᴸ s (numᴸ n))
barren-foreseen = one-number barrenᵗ tt

module _ (p : Product) (l n fuel : Nat) (δ : Decisions) where
  private
    made : Pairᴸ → Nat
    made v = entries p l fuel δ (fst (fields v)) (snd (fields v))

  captured-entries : made (capturedᴸ (left []) (numᴸ n)) ≤ times (successes fuel δ (tops (Foreseen.draw (captured-foreseen (left []) n)))) l
  captured-entries = entries-foreseen (captured-foreseen (left []) n) l fuel δ p

  early-entries : made (earlyᴸ (left []) (numᴸ n)) ≤ times (successes fuel δ (tops (Foreseen.draw (early-foreseen (left []) n)))) l
  early-entries = entries-foreseen (early-foreseen (left []) n) l fuel δ p

  barren-entries : made (barrenᴸ (left []) (numᴸ n)) ≤ times (successes fuel δ (tops (Foreseen.draw (barren-foreseen (left []) n)))) l
  barren-entries = entries-foreseen (barren-foreseen (left []) n) l fuel δ p

------------------------------------------------------------------------
-- A RIGHT FORECAST WITHOUT REUSE. The sum adds no draw to those of `x`, and the second field begins
-- with all of them.

nothing-added : (s : Supply) (x : Natᴸ) (i : ID) → insideᴺ i (_+ᴸ_ s x zeroᴸ) → insideᴺ i x
nothing-added s zeroᴸ          i ()
nothing-added s (sucᴸ x)       i o             = nothing-added (left (left s)) x i o
nothing-added s (choiceᴺ j x y) i (inl e)       = inl e
nothing-added s (choiceᴺ j x y) i (inr (inl o)) = inr (inl (nothing-added s x i o))
nothing-added s (choiceᴺ j x y) i (inr (inr o)) = inr (inr (nothing-added s y i o))
nothing-added s failᴺ          i ()

no-second-use : (s : Supply) (x y : Natᴸ) → Flat x → {Q : ID → Set} → Led Q (tops x) y → (noted : ID → Bool) → ((i : ID) → i occurs-in observeNat y → noted i ≡ true)
              → (n : Nat) (δ : Decisions) → records noted n δ (observeNat (_+ᴸ_ s x zeroᴸ)) ≡ successes n δ (observeNat (_+ᴸ_ s x zeroᴸ))
no-second-use s x y f led noted all n δ = no-reuse noted n δ (observeNat (_+ᴸ_ s x zeroᴸ))
  λ i o → all i (top-inside led i (inside-top x f i (nothing-added s x i (observed-key i (_+ᴸ_ s x zeroᴸ) o))))

barren-no-reuse : (n fuel : Nat) (δ : Decisions) (noted : ID → Bool) → let f = barren-foreseen (left []) n in
                  ((i : ID) → i occurs-in observeNat (Foreseen.field₂ f) → noted i ≡ true)
                → records noted fuel δ (observeNat (Foreseen.field₁ f)) ≡ successes fuel δ (observeNat (Foreseen.field₁ f))
barren-no-reuse n fuel δ noted all = no-second-use (left (left (right (left [])))) (upToᴸ _ (numᴸ n)) _ (upTo-flat _ (numᴸ n) (num-flat n)) (upTo-led _ _ (upTo-flat _ (numᴸ n) (num-flat n))) noted all fuel δ
