{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15C: what a client may assume of a constraint solver. The `Space` says what
-- constraints mean, and names no solver. A `Domain` is a solver for a space. Its laws
-- speak of membership, valuation by valuation, and never of the text of a store.
module CA15C.Signature where

open import Kics.Base
open import Kics.Bag using (Dec; sym; trans; subst)
open import CA13H.Language using (_⇔_)
open import CA15C.Finite using (Once; size; size-same)

------------------------------------------------------------------------
-- 1. The meaning: contexts, valuations, constraints

record Space : Set₁ where
  field
    Cxt  : Set
    Elem : Set                                  -- what an unknown can be
    Val  : Cxt → Set                            -- total valuations
    Con  : Cxt → Set
    Sat  : (Γ : Cxt) → Val Γ → Con Γ → Set
    -- One more unknown. A valuation is extended by any element, and restricted by
    -- forgetting it.
    _▹       : Cxt → Cxt
    add      : (Γ : Cxt) → Val Γ → Elem → Val (Γ ▹)
    restrict : (Γ : Cxt) → Val (Γ ▹) → Val Γ
    restrict-add : (Γ : Cxt) (ρ : Val Γ) (a : Elem) → restrict Γ (add Γ ρ a) ≡ ρ

------------------------------------------------------------------------
-- 2. What a solver may say of a set of valuations. Each claim carries its evidence: a
-- particular member, or a refutation. `undecided` claims nothing.

data Verdict {A : Set} (P : A → Set) : Set where
  confirmed : (a : A) → P a → Verdict P
  refuted   : ((a : A) → P a → ⊥) → Verdict P
  undecided : Verdict P

Decided : {A : Set} {P : A → Set} → Verdict P → Set
Decided (confirmed _ _) = ⊤
Decided (refuted _)     = ⊤
Decided undecided       = ⊥

------------------------------------------------------------------------
-- 3. The solver: the least that the client of `Client` needs

module _ (S : Space) where
  open Space S

  -- The valuations that restrict to `ρ` and have `P`.
  Above : (Γ : Cxt) → (Val (Γ ▹) → Set) → Val Γ → Set
  Above Γ P ρ = Σ (Val (Γ ▹)) λ ω → P ω × (restrict Γ ω ≡ ρ)

  record Domain : Set₁ where
    field
      Store : Cxt → Set
      In    : (Γ : Cxt) → Val Γ → Store Γ → Set

      start : (Γ : Cxt) → Store Γ
      tell  : (Γ : Cxt) → Store Γ → Con Γ → Store Γ
      fresh : (Γ : Cxt) → Store Γ → Store (Γ ▹)
      hide  : (Γ : Cxt) → Store (Γ ▹) → Store Γ
      check : (Γ : Cxt) (σ : Store Γ) → Verdict (λ ρ → In Γ ρ σ)

      start-in  : (Γ : Cxt) (ρ : Val Γ) → In Γ ρ (start Γ)
      tell-law  : (Γ : Cxt) (σ : Store Γ) (c : Con Γ) (ρ : Val Γ) → In Γ ρ (tell Γ σ c) ⇔ (In Γ ρ σ × Sat Γ ρ c)
      fresh-law : (Γ : Cxt) (σ : Store Γ) (ω : Val (Γ ▹)) → In (Γ ▹) ω (fresh Γ σ) ⇔ In Γ (restrict Γ ω) σ
      hide-law  : (Γ : Cxt) (σ : Store (Γ ▹)) (ρ : Val Γ) → In Γ ρ (hide Γ σ) ⇔ Above Γ (λ ω → In (Γ ▹) ω σ) ρ

  ----------------------------------------------------------------------
  -- 4. Extras. None is implied by the laws, and no client gets one without asking.

  module _ (D : Domain) where
    open Domain D

    -- Every contradiction is found, and every other store gets a witness.
    Complete : Set
    Complete = (Γ : Cxt) (σ : Store Γ) → Decided (check Γ σ)

    Entails : (Γ : Cxt) → Store Γ → Con Γ → Set
    Entails Γ σ c = (ρ : Val Γ) → In Γ ρ σ → Sat Γ ρ c

    Entailing : Set
    Entailing = (Γ : Cxt) (σ : Store Γ) (c : Con Γ) → Dec (Entails Γ σ c)

    -- The members, perhaps more than once.
    Lists : (Γ : Cxt) → Store Γ → List (Val Γ) → Set
    Lists Γ σ xs = (ρ : Val Γ) → (ρ ∈ xs) ⇔ In Γ ρ σ

    Listing : Set
    Listing = (Γ : Cxt) (σ : Store Γ) → Σ (List (Val Γ)) (Lists Γ σ)

    -- The number of members: some list has each of them once, and has this length. The
    -- list is evidence, and the number need not be computed from it. Without it the claim
    -- would be empty for a store with infinitely many members.
    Counts : (Γ : Cxt) → Store Γ → Nat → Set
    Counts Γ σ n = Σ (List (Val Γ)) λ xs → Lists Γ σ xs × (Once xs × (size xs ≡ n))

    -- Which list it is makes no difference: a store has one number at most.
    one-number : (Γ : Cxt) (σ : Store Γ) {m n : Nat} → Counts Γ σ m → Counts Γ σ n → m ≡ n
    one-number Γ σ (xs , l , o , e) (ys , k , p , f) = trans (sym e) (trans
      (size-same xs ys o p (λ ρ i → snd (k ρ) (fst (l ρ) i)) λ ρ i → snd (l ρ) (fst (k ρ) i)) f)

    -- Whatever the space, finite or not: zero says that there is no member.
    zero-is-empty : (Γ : Cxt) (σ : Store Γ) → Counts Γ σ zero → (ρ : Val Γ) → In Γ ρ σ → ⊥
    zero-is-empty Γ σ ([] , l , _) ρ i = snd (l ρ) i

    Counting : Set
    Counting = (Γ : Cxt) (σ : Store Γ) → Σ Nat (Counts Γ σ)

    --------------------------------------------------------------------
    -- 5. What follows for every solver

    -- A fresh unknown is free: it can be any element, whatever the store says.
    any-element : (Γ : Cxt) (σ : Store Γ) (ρ : Val Γ) (a : Elem) → In (Γ ▹) (add Γ ρ a) (fresh Γ σ) ⇔ In Γ ρ σ
    any-element Γ σ ρ a = let f , g = fresh-law Γ σ (add Γ ρ a) ; e = restrict-add Γ ρ a in
      (λ m → subst (λ ρ → In Γ ρ σ) e (f m)) , λ m → g (subst (λ ρ → In Γ ρ σ) (sym e) m)

    -- Hiding it again changes nothing. This needs an element: with none, no valuation
    -- could be extended.
    fresh-hide : Elem → (Γ : Cxt) (σ : Store Γ) (ρ : Val Γ) → In Γ ρ (hide Γ (fresh Γ σ)) ⇔ In Γ ρ σ
    fresh-hide a Γ σ ρ = let f , g = hide-law Γ (fresh Γ σ) ρ in
      (λ m → let ω , i , e = f m in subst (λ ρ → In Γ ρ σ) e (fst (fresh-law Γ σ ω) i)) ,
      λ m → g (add Γ ρ a , snd (any-element Γ σ ρ a) m , restrict-add Γ ρ a)

    -- The universal property of hiding: what holds of all restrictions is what holds of
    -- the hidden store. Left to right a member is its own witness. Right to left the
    -- witness is the one that `hide-law` gives.
    Strongest : (Γ : Cxt) → Store (Γ ▹) → (Val Γ → Set) → Set₁
    Strongest Γ σ H = (Q : Val Γ → Set) → ((ρ : Val Γ) → H ρ → Q ρ) ⇔ ((ω : Val (Γ ▹)) → In (Γ ▹) ω σ → Q (restrict Γ ω))

    hide-strongest : (Γ : Cxt) (σ : Store (Γ ▹)) → Strongest Γ σ (λ ρ → In Γ ρ (hide Γ σ))
    hide-strongest Γ σ Q = (λ h ω i → h (restrict Γ ω) (snd (hide-law Γ σ (restrict Γ ω)) (ω , i , refl))) ,
      λ h ρ m → let ω , i , e = fst (hide-law Γ σ ρ) m in subst Q e (h ω i)

    -- And it says no less than the law: whatever has the property is the projection.
    strongest-above : (Γ : Cxt) (σ : Store (Γ ▹)) (H : Val Γ → Set) → Strongest Γ σ H → (ρ : Val Γ) → H ρ ⇔ Above Γ (λ ω → In (Γ ▹) ω σ) ρ
    strongest-above Γ σ H u ρ = (λ h → snd (u (Above Γ λ ω → In (Γ ▹) ω σ)) (λ ω i → ω , i , refl) ρ h) ,
      λ { (ω , i , e) → subst H e (fst (u H) (λ _ h → h) ω i) }

  ----------------------------------------------------------------------
  -- 6. Entailment comes free with completeness, if each constraint has a complement

  record Complement : Set where
    field
      against     : (Γ : Cxt) → Con Γ → Con Γ
      against-law : (Γ : Cxt) (ρ : Val Γ) (c : Con Γ) → Sat Γ ρ (against Γ c) ⇔ (Sat Γ ρ c → ⊥)
      decide      : (Γ : Cxt) (ρ : Val Γ) (c : Con Γ) → Dec (Sat Γ ρ c)

  entailing : (D : Domain) → Complement → Complete D → Entailing D
  entailing D K total Γ σ c = by (check Γ (tell Γ σ (against Γ c))) (total Γ (tell Γ σ (against Γ c)))
    where
    open Domain D
    open Complement K
    open Dec
    by : (v : Verdict λ ρ → In Γ ρ (tell Γ σ (against Γ c))) → Decided v → Dec (Entails D Γ σ c)
    by (confirmed ρ m) _ = no λ h → let i , s = fst (tell-law Γ σ (against Γ c) ρ) m in fst (against-law Γ ρ c) s (h ρ i)
    by (refuted r)     _ = yes λ ρ i → held ρ i (decide Γ ρ c)
      where
      held : (ρ : Val Γ) → In Γ ρ σ → Dec (Sat Γ ρ c) → Sat Γ ρ c
      held ρ i (yes s) = s
      held ρ i (no n)  = ⊥-elim (r ρ (snd (tell-law Γ σ (against Γ c) ρ) (i , snd (against-law Γ ρ c) n)))
