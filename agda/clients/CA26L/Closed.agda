{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26L, what the searches return, for every target, both bounds and EVERY fuel, without
-- a tree. The proof is one for all guards that ask for one number some times and then for the
-- other one some times, so for any two worths above 0. It follows CA23N's, where each number
-- is asked for once. From the second time on the number is known, and that costs no fuel.
module CA26L.Closed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Supplies using (Below; sides)
open import Kics.Examples using (upToᴸ)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (nat; ∅; _▸_; Ctx; Var; here; there)
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (walk; single; drawn; followed; Reaches; module Places)
open import CA11H.Closed using (only-if)
open import CA13D.Arithmetic using (_*_)
open import CA15E.Prune using (erase)
open import CA18B.Syntax using (Guard; Sum; guard-of; guarded)
open import CA18B.Hints using (Item; at; items; Left; less-one; items-tree; number-tree)
open import CA18B.Justified using (erased; plain-erased)
open import CA18B.Payment using (the; ones; twos)
open import CA26L.Query

-- u of the number that is asked for first, each worth e + 1, and v of the other one, each
-- worth m + 1. `pair-of` is given the two in this order.
expected-of : (e m : Nat) (pair-of : Nat → Nat → Nat × Nat) (t first second fuel : Nat) → Outcome (Nat × Nat)
expected-of e m pair-of t b c fuel = walk fuel b λ u f → walk f c λ v _ → only-if t (suc e * u + suc m * v) (single (pair-of u v))

expected : Form → (t b c fuel : Nat) → Outcome (Nat × Nat)
expected small-first   t b c = expected-of 1 2 (λ x y → x , y) t b c
expected large-first   t b c = expected-of 2 1 (λ y x → x , y) t c b
expected bindings-only t b c = expected-of 1 2 (λ x y → x , y) t b c

------------------------------------------------------------------------
-- The guards, read from the generated terms

guard-offer guard-turned guard-swapped : Guard
guard-offer   = the (guard-of offerᴱ) tt
guard-turned  = the (guard-of turnedᴱ) tt
guard-swapped = the (guard-of swappedᴱ) tt

Scope : Ctx
Scope = ∅ ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat

-- CA18B calls the place of the outer binding `ones` and that of the inner one `twos`.
scoped : (t b c u v : Nat) → Envᴸ Scope
scoped t b c u v = ((((tt , numᴸ t) , numᴸ b) , numᴸ c) , ones u) , twos v

offer-seen : (t b c : Nat) → tree-of small-first t b c ≡ guarded (Guard.sum guard-offer) (right (right (left []))) t (scoped t b c b c) (pairᴸ (ones b) (twos c))
offer-seen t b c = refl

turned-seen : (t b c : Nat) → tree-of large-first t b c ≡ guarded (Guard.sum guard-turned) (right (right (left []))) t (scoped t b c c b) (pairᴸ (twos b) (ones c))
turned-seen t b c = refl

swapped-seen : (t b c : Nat) → tree-of bindings-only t b c ≡ guarded (Guard.sum guard-swapped) (right (right (left []))) t (scoped t b c c b) (pairᴸ (twos b) (ones c))
swapped-seen t b c = refl

-- The variable x, k times
repeated : Nat → Var Scope nat → List (Item Scope) → List (Item Scope)
repeated zero    x us = us
repeated (suc k) x us = at x ∷ repeated k x us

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

  -- The places of the two bindings, as the generator chose them
  p q : Supply
  p = left (left (left []))
  q = left (left (right (left [])))

  apart : (i : ID) → Below p i → Below q i → ⊥
  apart = sides (false ∷ []) (false ∷ false ∷ []) (left [])

  -- A number that is known by now
  known : {A : Set} (k : Nat → Tree A) (m v : Nat) (s : Supply) (f : Nat) (δ : Decisions) → Reaches s m v δ
        → search f δ (observeNat (upToᴸ s (numᴸ m)) >>=ᵀ k) ≡ search f δ (k v)
  known k m v s f δ r = trans (followed (λ a → observeNat a >>=ᵀ k) (λ _ _ _ → refl) m v s f δ r) (cong (λ u → search f δ (u >>=ᵀ k)) (numeral v))

-- `z` is the variable that is asked for first, drawn at `r` up to `u`, and `w` the other one,
-- drawn at `s` up to `v`.
module _ (e m t : Nat) (γ : Envᴸ Scope) (z w : Var Scope nat) (r s : Supply) (far : (i : ID) → Below r i → Below s i → ⊥) (u v : Nat)
         (z-is : valueᴸ z γ ≡ upToᴸ r (numᴸ u)) (w-is : valueᴸ w γ ≡ upToᴸ s (numᴸ v))
         (T : Tree (Nat × Nat)) (pair-of : Nat → Nat → Nat × Nat)
         (made : (x y f : Nat) (δ : Decisions) → Reaches r u x δ → Reaches s v y δ → search f δ T ≡ single (pair-of x y)) where

  private
    module R = Places r s far
    module S = Places s r (λ i a b → far i b a)

    rest : Left → List (Item Scope) → Tree (Nat × Nat)
    rest o us = erase (items-tree γ [] T o us)

    number : List (Item Scope) → Left → Natᴸ → Tree (Nat × Nat)
    number us o a = erase (number-tree γ [] T o a us)

    -- A number that is there is taken away, and that is all.
    counted : (us : List (Item Scope)) (n : Nat) (o : Left) → number us o (numᴸ n) ≡ rest (taken n o) us
    counted us zero    o = refl
    counted us (suc n) o = counted us n (less-one o)

    -- Asked for again, k times
    again : (x : Var Scope nat) (d : Supply) (n i : Nat) → valueᴸ x γ ≡ upToᴸ d (numᴸ n) → (us : List (Item Scope)) (k : Nat) (o : Left) (f : Nat) (δ : Decisions) → Reaches d n i δ
          → search f δ (rest o (repeated k x us)) ≡ search f δ (rest (taken (k * i) o) us)
    again x d n i h us zero    o f δ c = refl
    again x d n i h us (suc k) o f δ c = trans (cong (λ a → search f δ (number (repeated k x us) o a)) h)
      (trans (followed (number (repeated k x us) o) (λ _ _ _ → refl) n i d f δ c)
      (trans (cong (search f δ) (counted (repeated k x us) i o))
      (trans (again x d n i h us k (taken i o) f δ c) (cong (λ l → search f δ (rest l us)) (taken-after i (k * i) o)))))

    -- At the end of the items the target has to be used up.
    decides : (k n f : Nat) (δ : Decisions) {o : Outcome (Nat × Nat)} → search f δ T ≡ o → search f δ (rest (taken n (just k)) []) ≡ only-if k n o
    decides zero    zero    f δ e = trans (cong (search f δ) (plain-erased γ [] T T)) e
    decides (suc k) zero    f δ e = refl
    decides zero    (suc n) f δ e = cong (λ o → search f δ (rest o [])) (taken-none n)
    decides (suc k) (suc n) f δ e = decides k n f δ e

  along : (fuel : Nat) → search fuel [] (rest (just t) (repeated (suc e) z (repeated (suc m) w []))) ≡ expected-of e m pair-of t u v fuel
  along fuel =
    trans (cong (λ a → search fuel [] (number (repeated e z ws) (just t) a)) z-is)
    (drawn (number (repeated e z ws) (just t)) (λ _ _ _ → refl) _ u r fuel [] (λ _ _ → refl) λ x f ε rx kx →
    trans (cong (search f ε) (counted (repeated e z ws) x (just t)))
    (trans (again z r u x z-is ws e (taken x (just t)) f ε rx)
    (trans (cong (λ o → search f ε (rest o ws)) (taken-after x (e * x) (just t)))
    (trans (cong (λ a → search f ε (number (repeated m w []) (after x) a)) w-is)
    (drawn (number (repeated m w []) (after x)) (λ _ _ _ → refl) _ v s f ε (R.still-open [] ε (λ _ _ → refl) kx) λ y g ζ ry ky →
    trans (cong (search g ζ) (counted (repeated m w []) y (after x)))
    (trans (again w s v y w-is [] m (taken y (after x)) g ζ ry)
    (trans (cong (λ o → search g ζ (rest o [])) (trans (taken-after y (m * y) (after x)) (taken-after (suc e * x) (suc m * y) (just t))))
    (decides t (suc e * x + suc m * y) g ζ (made x y g ζ (R.still-reached u x ε ζ ky rx) ry)))))))))
    where
    ws : List (Item Scope)
    ws = repeated (suc m) w []
    after : Nat → Left
    after x = taken (suc e * x) (just t)

closed : (form : Form) (t b c fuel : Nat) → result form t b c fuel ≡ expected form t b c fuel
closed small-first t b c fuel = trans (cong (search fuel []) (sym (erased (Guard.sum guard-offer) (right (right (left []))) t (scoped t b c b c) (pairᴸ (ones b) (twos c)) [])))
  (along 1 2 t (scoped t b c b c) (there here) here p q apart b c refl refl _ _ (λ x y f δ rx ry → trans (known _ b x p f δ rx) (known _ c y q f δ ry)) fuel)
closed large-first t b c fuel = trans (cong (search fuel []) (sym (erased (Guard.sum guard-turned) (right (right (left []))) t (scoped t b c c b) (pairᴸ (twos b) (ones c)) [])))
  (along 2 1 t (scoped t b c c b) (there here) here p q apart c b refl refl _ _ (λ y x f δ ry rx → trans (known _ b x q f δ rx) (known _ c y p f δ ry)) fuel)
closed bindings-only t b c fuel = trans (cong (search fuel []) (sym (erased (Guard.sum guard-swapped) (right (right (left []))) t (scoped t b c c b) (pairᴸ (twos b) (ones c)) [])))
  (along 1 2 t (scoped t b c c b) here (there here) q p (λ i a b → apart i b a) b c refl refl _ _ (λ x y f δ rx ry → trans (known _ b x q f δ rx) (known _ c y p f δ ry)) fuel)

-- The guard and not the bindings decides which number is drawn first.
guard-decides : (t b c fuel : Nat) → result bindings-only t b c fuel ≡ result small-first t b c fuel
guard-decides t b c fuel = trans (closed bindings-only t b c fuel) (sym (closed small-first t b c fuel))
