{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11H: what the search of each query returns, for every target, bounds and
-- EVERY fuel, without a tree, an identity or a set of decisions. `closed` proves it of
-- the generated programs by following the search. The source isn't used here. The walk
-- and the lemmas about one draw are step CA10F's.
module CA11H.Closed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Supplies using (Below; sides)
open import Kics.Examples
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (walk; single; Asks; drawn; followed; Reaches; Open; Keeps; module Places)
open import CA11H.Workload

------------------------------------------------------------------------
-- The closed form. A rejected pair is an empty and complete outcome.

only-if : {A : Set} → Nat → Nat → Outcome A → Outcome A
only-if zero    zero    o = o
only-if (suc t) (suc k) o = only-if t k o
only-if _       _       o = outcome [] exhausted

expected : Query → (t b c fuel : Nat) → Outcome (Nat × Nat)
expected tied  t b c fuel = walk fuel b λ x f → walk f c λ y _ → only-if t (x + (y + y)) (single (x , y))
-- The guard's own draw comes first, since the guard is asked first.
expected loose t b c fuel = walk fuel b λ g f → walk f c λ y e → only-if t (g + (y + y)) (walk e b λ x _ → single (x , y))

------------------------------------------------------------------------
-- The arithmetic of the guard, on lifted numbers. None of it depends on a supply.

private
  sucs : Nat → Natᴸ → Natᴸ
  sucs zero    a = a
  sucs (suc k) a = sucᴸ (sucs k a)

  plus : (k : Nat) (s : Supply) (a : Natᴸ) → (s +ᴸ numᴸ k) a ≡ sucs k a
  plus zero    s a = refl
  plus (suc k) s a = cong sucᴸ (plus k (left (left s)) a)

  sucs-sucs : (j k : Nat) (a : Natᴸ) → sucs j (sucs k a) ≡ sucs (j + k) a
  sucs-sucs zero    k a = refl
  sucs-sucs (suc j) k a = cong sucᴸ (sucs-sucs j k a)

  sucs-num : (j k : Nat) → sucs j (numᴸ k) ≡ numᴸ (j + k)
  sucs-num zero    k = refl
  sucs-num (suc j) k = cong sucᴸ (sucs-num j k)

  +-assoc : (i j k : Nat) → ((i + j) + k) ≡ (i + (j + k))
  +-assoc zero    j k = refl
  +-assoc (suc i) j k = cong suc (+-assoc i j k)

  -- What `minus` asks for below some successors, it asks for at the top.
  through : (k : Nat) (s : Supply) (m : Natᴸ) (i : ID) (l r : Natᴸ)
          → minusᴸ s m (sucs k (choiceᴺ i l r)) ≡ choiceᴺ i (minusᴸ s m (sucs k l)) (minusᴸ s m (sucs k r))
  through zero    s m i l r = refl
  through (suc k) s m i l r = cong (lessᴸ (left s)) (through k (left (left (right s))) m i l r)

  -- What is left of `t` after `k`: a number or a failure.
  remainder : Nat → Nat → Natᴸ
  remainder t       zero    = numᴸ t
  remainder zero    (suc k) = failᴺ
  remainder (suc t) (suc k) = remainder t k

  one-less : (t k : Nat) (s : Supply) → lessᴸ s (remainder t k) ≡ remainder t (suc k)
  one-less zero    zero    s = refl
  one-less (suc t) zero    s = refl
  one-less zero    (suc k) s = refl
  one-less (suc t) (suc k) s = one-less t k s

  subtracted : (t k : Nat) (s : Supply) → minusᴸ s (numᴸ t) (numᴸ k) ≡ remainder t k
  subtracted t zero    s = refl
  subtracted t (suc k) s = trans (cong (lessᴸ (left s)) (subtracted t k (left (left (right s))))) (one-less t k (left s))

  decides : (t k : Nat) (s : Supply) (p : Pairᴸ) (f : Nat) (δ : Decisions)
          → search f δ (observePair (settledᴸ s (remainder t k) p)) ≡ only-if t k (search f δ (observePair p))
  decides zero    zero    s p f δ = refl
  decides (suc t) zero    s p f δ = refl
  decides zero    (suc k) s p f δ = refl
  decides (suc t) (suc k) s p f δ = decides t k s p f δ

------------------------------------------------------------------------
-- The guard of a pair `p`, on a count drawn at `d` and one drawn at `e`

module Guard (t : Nat) (s₁ s₂ s₃ s₄ d e : Supply) (apart : (i : ID) → Below d i → Below e i → ⊥) (p : Pairᴸ) where

  asked : Natᴸ → Tree (Nat × Nat)
  asked a = observePair (settledᴸ s₁ (minusᴸ s₂ (numᴸ t) a) p)

  guard : Natᴸ → Natᴸ → Tree (Nat × Nat)
  guard a b = asked ((s₃ +ᴸ a) ((s₄ +ᴸ b) b))

  private
    asks : (k : Nat) → Asks (λ a → asked (sucs k a))
    asks k i l r = cong (λ z → observePair (settledᴸ s₁ z p)) (through k s₂ (numᴸ t) i l r)

  -- The second use of the count drawn at `e` makes no choice of its own.
  guarded : (K : Nat → Nat → Nat → Outcome (Nat × Nat)) (b c f : Nat) (δ : Decisions) → Open d δ → Open e δ
          → ((x y g : Nat) (ε : Decisions) → Reaches d b x ε → Reaches e c y ε
             → ((i : ID) → (Below d i → ⊥) → (Below e i → ⊥) → decided i ε ≡ decided i δ)
             → search g ε (observePair p) ≡ K x y g)
          → search f δ (guard (upToᴸ d (numᴸ b)) (upToᴸ e (numᴸ c)))
            ≡ walk f b λ x g → walk g c λ y h → only-if t (x + (y + y)) (K x y h)
  guarded K b c f δ od oe h =
    drawn (λ a → guard a E) (λ _ _ _ → refl) _ b d f δ od λ x g ε rx kx →
    trans (cong (λ a → search g ε (asked a)) (plus x s₃ ((s₄ +ᴸ E) E)))
    (drawn (λ a → asked (sucs x ((s₄ +ᴸ a) E))) (λ i l r → asks x i _ _) _ c e g ε (still-open δ ε oe kx) λ y j ζ ry ky →
    trans (cong (λ a → search j ζ (asked (sucs x a))) (plus y s₄ E))
    (trans (cong (λ a → search j ζ (asked a)) (sucs-sucs x y E))
    (trans (followed (λ a → asked (sucs (x + y) a)) (asks (x + y)) c y e j ζ ry)
    (trans (cong (λ a → search j ζ (asked a)) (trans (sucs-num (x + y) y) (cong numᴸ (+-assoc x y y))))
    (trans (cong (λ z → search j ζ (observePair (settledᴸ s₁ z p))) (subtracted t (x + (y + y)) s₂))
    (trans (decides t (x + (y + y)) s₁ p j ζ)
    (cong (only-if t (x + (y + y)))
      (h x y j ζ (still-reached b x ε ζ ky rx) ry λ i nd ne → trans (ky i ne) (kx i nd)))))))))
    where
    E = upToᴸ e (numᴸ c)
    open Places d e apart

------------------------------------------------------------------------
-- The pair itself

private
  numeral : (m : Nat) → observeNat (numᴸ m) ≡ ret m
  numeral zero    = refl
  numeral (suc m) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (numeral m)

  at-numeral : {A : Set} (k : Nat → Tree A) (v f : Nat) (δ : Decisions) → search f δ (observeNat (numᴸ v) >>=ᵀ k) ≡ search f δ (k v)
  at-numeral k v f δ = cong (λ t → search f δ (t >>=ᵀ k)) (numeral v)

  known : {A : Set} (k : Nat → Tree A) (m v f : Nat) (s : Supply) (δ : Decisions) → Reaches s m v δ
        → search f δ (observeNat (upToᴸ s (numᴸ m)) >>=ᵀ k) ≡ search f δ (k v)
  known k m v f s δ r = trans (followed (λ a → observeNat a >>=ᵀ k) (λ _ _ _ → refl) m v s f δ r) (at-numeral k v f δ)

  -- The places of the draws of `change`, and of the guard's own in `redrawn`, as the
  -- generator chose them, and those of the calls in the guard, which choose nothing.
  -- Agda compares them all with the generated programs below.
  p q r g₁ g₂ g₃ g₄ : Supply
  p = left (left (left []))
  q = left (left (right (left [])))
  r = left (left (right (left (right (right (left (right (right (right (left []))))))))))
  g₁ = left (right (right (left [])))
  g₂ = left (left (right (right (right (left [])))))
  g₃ = left (left (right (right (left (right (right (right (left []))))))))
  g₄ = left (left (right (right (left (right (right (left (right (right (right (left [])))))))))))

closed : (w : Query) (t b c fuel : Nat) → result w t b c fuel ≡ expected w t b c fuel
closed tied t b c fuel =
  Guard.guarded t g₁ g₂ g₃ g₄ p q (sides (false ∷ []) (false ∷ false ∷ []) (left [])) (pairᴸ (upToᴸ p (numᴸ b)) (upToᴸ q (numᴸ c)))
    (λ x y _ → single (x , y)) b c fuel [] (λ _ _ → refl) (λ _ _ → refl) λ x y f δ rx ry _ →
    trans (known _ b x f p δ rx) (known _ c y f q δ ry)
closed loose t b c fuel =
  Guard.guarded t g₁ g₂ g₃ g₄ r q (λ i u v → sides (false ∷ []) (false ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ true ∷ []) (right (left [])) i v u)
    (pairᴸ (upToᴸ p (numᴸ b)) (upToᴸ q (numᴸ c)))
    (λ g y f → walk f b λ x _ → single (x , y)) b c fuel [] (λ _ _ → refl) (λ _ _ → refl) λ g y f δ _ ry k →
    drawn (λ a → observeNat a >>=ᵀ λ x → observeNat (upToᴸ q (numᴸ c)) >>=ᵀ λ y → ret (x , y)) (λ _ _ _ → refl) _ b p f δ
      (λ i u → k i (λ v → sides (false ∷ []) (false ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ true ∷ true ∷ []) (left []) i u v)
                   (λ v → sides (false ∷ []) (false ∷ false ∷ []) (left []) i u v)) λ x h ε _ kp →
    trans (at-numeral _ x h ε) (known _ c y h q ε
      (Places.still-reached q p (λ i u v → sides (false ∷ []) (false ∷ false ∷ []) (left []) i v u) c y δ ε kp ry))
