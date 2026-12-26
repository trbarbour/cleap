{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23N, what the searches of both programs return, for every target, both bounds and
-- EVERY fuel, without a tree. Both guards ask for the outer draw first. The proof is one for
-- both, over the number that is drawn first, the other one, and the pair that is made of
-- them. It follows CA21O's.
module CA23N.Closed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Supplies using (Below; sides)
open import Kics.Examples using (upToᴸ)
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (nat; ∅; _▸_; Ctx; here; there)
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (walk; single; drawn; followed; Reaches; module Places)
open import CA11H.Closed using (only-if)
open import CA15E.Prune using (erase)
open import CA18B.Syntax using (Guard; Sum; guard-of; guarded)
open import CA18B.Hints using (Item; at; Left; less-one; items-tree; number-tree)
open import CA18B.Justified using (erased; plain-erased)
open import CA18B.Payment using (the; ones; twos)
open import CA23N.Query

-- `pair-of` is given the number that is drawn first and then the other one.
expected-of : (pair-of : Nat → Nat → Nat × Nat) (t first second fuel : Nat) → Outcome (Nat × Nat)
expected-of pair-of t u v fuel = walk fuel u λ x f → walk f v λ y _ → only-if t (x + y) (single (pair-of x y))

expected turned-expected : (t b c fuel : Nat) → Outcome (Nat × Nat)
expected        t b c = expected-of (λ x y → x , y) t b c
turned-expected t b c = expected-of (λ y x → x , y) t c b

------------------------------------------------------------------------
-- The guards, read from the generated terms

guard-adding guard-turned : Guard
guard-adding  = the (guard-of addingᴱ) tt
guard-turned = the (guard-of turnedᴱ) tt

Scope : Ctx
Scope = ∅ ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat

-- CA18B calls the place of the first draw `ones` and that of the second `twos`.
scoped : (t b c u v : Nat) → Envᴸ Scope
scoped t b c u v = ((((tt , numᴸ t) , numᴸ b) , numᴸ c) , ones u) , twos v

adding-seen : (t b c : Nat) → tree-of t b c ≡ guarded (Guard.sum guard-adding) (right (right (left []))) t (scoped t b c b c) (pairᴸ (ones b) (twos c))
adding-seen t b c = refl

turned-seen : (t b c : Nat) → turned-tree t b c ≡ guarded (Guard.sum guard-turned) (right (right (left []))) t (scoped t b c c b) (pairᴸ (twos b) (ones c))
turned-seen t b c = refl

------------------------------------------------------------------------
-- Following the search

private
  taken : Nat → Left → Left
  taken zero    o = o
  taken (suc k) o = taken k (less-one o)

  taken-after : (j k : Nat) (o : Left) → taken k (taken j o) ≡ taken (j + k) o
  taken-after zero    k o = refl
  taken-after (suc j) k o = taken-after j k (less-one o)

  taken-none : (k : Nat) → taken k nothing ≡ nothing
  taken-none zero    = refl
  taken-none (suc k) = taken-none k

  numeral : (m : Nat) → observeNat (numᴸ m) ≡ ret m
  numeral zero    = refl
  numeral (suc m) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (numeral m)

  -- The places of the two draws, as the generator chose them
  p q : Supply
  p = left (left (left []))
  q = left (left (right (left [])))

  apart : (i : ID) → Below p i → Below q i → ⊥
  apart = sides (false ∷ []) (false ∷ false ∷ []) (left [])

  module P = Places p q apart
  module Q = Places q p (λ i u v → apart i v u)

  -- A number that is known by now
  known : {A : Set} (k : Nat → Tree A) (m v : Nat) (s : Supply) (f : Nat) (δ : Decisions) → Reaches s m v δ
        → search f δ (observeNat (upToᴸ s (numᴸ m)) >>=ᵀ k) ≡ search f δ (k v)
  known k m v s f δ r = trans (followed (λ a → observeNat a >>=ᵀ k) (λ _ _ _ → refl) m v s f δ r) (cong (λ u → search f δ (u >>=ᵀ k)) (numeral v))

module _ (t b c u v : Nat) (T : Tree (Nat × Nat)) (pair-of : Nat → Nat → Nat × Nat)
         (made : (x y f : Nat) (δ : Decisions) → Reaches p u x δ → Reaches q v y δ → search f δ T ≡ single (pair-of x y)) where

  private
    γ = scoped t b c u v

    rest : Left → List (Item Scope) → Tree (Nat × Nat)
    rest o us = erase (items-tree γ [] T o us)

    number : List (Item Scope) → Left → Natᴸ → Tree (Nat × Nat)
    number us o a = erase (number-tree γ [] T o a us)

    -- A number that is there is taken away, and that is all.
    counted : (us : List (Item Scope)) (n : Nat) (o : Left) → number us o (numᴸ n) ≡ rest (taken n o) us
    counted us zero    o = refl
    counted us (suc n) o = counted us n (less-one o)

    -- At the end of the items the target has to be used up.
    decides : (k n f : Nat) (δ : Decisions) {o : Outcome (Nat × Nat)} → search f δ T ≡ o → search f δ (rest (taken n (just k)) []) ≡ only-if k n o
    decides zero    zero    f δ e = trans (cong (search f δ) (plain-erased γ [] T T)) e
    decides (suc k) zero    f δ e = refl
    decides zero    (suc n) f δ e = cong (λ o → search f δ (rest o [])) (taken-none n)
    decides (suc k) (suc n) f δ e = decides k n f δ e

  along : (fuel : Nat) → search fuel [] (rest (just t) (at (there here) ∷ at here ∷ [])) ≡ expected-of pair-of t u v fuel
  along fuel =
    drawn (number (at here ∷ []) (just t)) (λ _ _ _ → refl) _ u p fuel [] (λ _ _ → refl) λ x f ε rx kx →
    trans (cong (search f ε) (counted (at here ∷ []) x (just t)))
    (drawn (number [] (taken x (just t))) (λ _ _ _ → refl) _ v q f ε (P.still-open [] ε (λ _ _ → refl) kx) λ y g ζ ry ky →
    trans (cong (search g ζ) (trans (counted [] y _) (cong (λ o → rest o []) (taken-after x y (just t)))))
    (decides t (x + y) g ζ (made x y g ζ (P.still-reached u x ε ζ ky rx) ry)))

closed : (t b c fuel : Nat) → result t b c fuel ≡ expected t b c fuel
closed t b c fuel = trans (cong (search fuel []) (sym (erased (Guard.sum guard-adding) (right (right (left []))) t (scoped t b c b c) (pairᴸ (ones b) (twos c)) [])))
  (along t b c b c _ _ (λ x y f δ rx ry → trans (known _ b x p f δ rx) (known _ c y q f δ ry)) fuel)

turned-closed : (t b c fuel : Nat) → turned-result t b c fuel ≡ turned-expected t b c fuel
turned-closed t b c fuel = trans (cong (search fuel []) (sym (erased (Guard.sum guard-turned) (right (right (left []))) t (scoped t b c c b) (pairᴸ (twos b) (ones c)) [])))
  (along t b c c b _ _ (λ y x f δ ry rx → trans (known _ b x q f δ rx) (known _ c y p f δ ry)) fuel)
