{-# OPTIONS --safe --cubical-compatible #-}

-- Lifted values read under decisions that are all given at once. `read ω t` is the
-- part of its value that `ω` determines: a choice that `ω` hasn't decided, and a
-- failure, are nothing. To demand `p` of `t` succeeds under `ω` exactly when `p` is
-- at most `read ω t`. So sharing and the order of demands are matters of `AtMost`,
-- and the search trees come in only through `reads-demand` and `reads-observe`.
module Link.Read where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Meaning.Approximation
open import Meaning.Decisions using (AtMostᴱ)
open import Link.Follow

------------------------------------------------------------------------
-- The generated type for each source type, as far as there is one

Lifted : Ty → Set
Lifted nat               = Natᴸ
Lifted (nat ⊗ nat)       = Pairᴸ
Lifted (nat ⊗ (_ ⊗ _))   = ⊥
Lifted ((_ ⊗ _) ⊗ _)     = ⊥

choiceOf : (τ : Ty) → ID → Lifted τ → Lifted τ → Lifted τ
choiceOf nat         = choiceᴺ
choiceOf (nat ⊗ nat) = choiceᴾ
choiceOf (nat ⊗ (_ ⊗ _)) i ()
choiceOf ((_ ⊗ _) ⊗ _)   i ()

-- What fails in the lifted type. Nothing is said where there is no such type.
Fails : (τ : Ty) → Lifted τ → Set
Fails nat         t = t ≡ failᴺ
Fails (nat ⊗ nat) t = t ≡ failᴾ

observe : (τ : Ty) → Lifted τ → Tree (Val τ)
observe nat         = observeNat
observe (nat ⊗ nat) = observePair
observe (nat ⊗ (_ ⊗ _)) ()
observe ((_ ⊗ _) ⊗ _)   ()

------------------------------------------------------------------------
-- Reading

readᴺ : Decisions → Natᴸ → Natᵖ
readᴺ ω zeroᴸ           = zeroᵖ
readᴺ ω (sucᴸ t)        = sucᵖ (readᴺ ω t)
readᴺ ω (choiceᴺ i l r) = pick (decided i ω) ⊥ᵖ (readᴺ ω l) (readᴺ ω r)
readᴺ ω failᴺ           = ⊥ᵖ

readᴾ : Decisions → Pairᴸ → Part (nat ⊗ nat)
readᴾ ω (pairᴸ a b)     = pairᵖ (readᴺ ω a) (readᴺ ω b)
readᴾ ω (choiceᴾ i l r) = pick (decided i ω) none (readᴾ ω l) (readᴾ ω r)
readᴾ ω failᴾ           = none

read : (τ : Ty) → Decisions → Lifted τ → Part τ
read nat         ω = readᴺ ω
read (nat ⊗ nat) ω = readᴾ ω
read (nat ⊗ (_ ⊗ _)) ω ()
read ((_ ⊗ _) ⊗ _)   ω ()

read-choice : (τ : Ty) (ω : Decisions) (i : ID) (l r : Lifted τ)
            → read τ ω (choiceOf τ i l r) ≡ pick (decided i ω) (nothingOf τ) (read τ ω l) (read τ ω r)
read-choice nat         ω i l r = refl
read-choice (nat ⊗ nat) ω i l r = refl
read-choice (nat ⊗ (_ ⊗ _)) ω i ()
read-choice ((_ ⊗ _) ⊗ _)   ω i ()

read-fails : (τ : Ty) (ω : Decisions) (t : Lifted τ) → Fails τ t → read τ ω t ≡ nothingOf τ
read-fails nat         ω t e = cong (readᴺ ω) e
read-fails (nat ⊗ nat) ω t e = cong (readᴾ ω) e
read-fails (nat ⊗ (_ ⊗ _)) ω ()
read-fails ((_ ⊗ _) ⊗ _)   ω ()

-- An environment of lifted values. They may hold the same choices, and choices
-- that the caller has decided.
Envᴸ : Ctx → Set
Envᴸ ∅       = ⊤
Envᴸ (Γ ▸ τ) = Envᴸ Γ × Lifted τ

valueᴸ : ∀ {Γ τ} → Var Γ τ → Envᴸ Γ → Lifted τ
valueᴸ here      (γ , t) = t
valueᴸ (there x) (γ , _) = valueᴸ x γ

readᴱ : (Γ : Ctx) → Decisions → Envᴸ Γ → Env Γ
readᴱ ∅       ω γ       = tt
readᴱ (Γ ▸ τ) ω (γ , t) = readᴱ Γ ω γ , read τ ω t

read-value : ∀ {Γ τ} (x : Var Γ τ) (ω : Decisions) (γ : Envᴸ Γ) → read τ ω (valueᴸ x γ) ≡ value x (readᴱ Γ ω γ)
read-value here      ω γ       = refl
read-value (there x) ω (γ , _) = read-value x ω γ

------------------------------------------------------------------------
-- The identities that a value holds

insideᴺ : ID → Natᴸ → Set
insideᴺ i zeroᴸ           = ⊥
insideᴺ i (sucᴸ t)        = insideᴺ i t
insideᴺ i (choiceᴺ j l r) = (i ≡ j) ⊎ (insideᴺ i l ⊎ insideᴺ i r)
insideᴺ i failᴺ           = ⊥

insideᴾ : ID → Pairᴸ → Set
insideᴾ i (pairᴸ a b)     = insideᴺ i a ⊎ insideᴺ i b
insideᴾ i (choiceᴾ j l r) = (i ≡ j) ⊎ (insideᴾ i l ⊎ insideᴾ i r)
insideᴾ i failᴾ           = ⊥

Inside : (τ : Ty) → ID → Lifted τ → Set
Inside nat         = insideᴺ
Inside (nat ⊗ nat) = insideᴾ
Inside (nat ⊗ (_ ⊗ _)) i ()
Inside ((_ ⊗ _) ⊗ _)   i ()

Insideᴱ : (Γ : Ctx) → ID → Envᴸ Γ → Set
Insideᴱ ∅       i γ       = ⊥
Insideᴱ (Γ ▸ τ) i (γ , t) = Insideᴱ Γ i γ ⊎ Inside τ i t

------------------------------------------------------------------------
-- Demanding a part, as a tree: it succeeds where the value has that part, and it
-- looks at nothing else

demandᴺ : Natᴸ → Natᵖ → Tree ⊤
demandᴺ t               ⊥ᵖ       = ret tt
demandᴺ zeroᴸ           zeroᵖ    = ret tt
demandᴺ zeroᴸ           (sucᵖ p) = fail
demandᴺ (sucᴸ t)        zeroᵖ    = fail
demandᴺ (sucᴸ t)        (sucᵖ p) = demandᴺ t p
demandᴺ (choiceᴺ i l r) zeroᵖ    = choice i (demandᴺ l zeroᵖ) (demandᴺ r zeroᵖ)
demandᴺ (choiceᴺ i l r) (sucᵖ p) = choice i (demandᴺ l (sucᵖ p)) (demandᴺ r (sucᵖ p))
demandᴺ failᴺ           zeroᵖ    = fail
demandᴺ failᴺ           (sucᵖ p) = fail

demandᴾ : Pairᴸ → Part (nat ⊗ nat) → Tree ⊤
demandᴾ t               none        = ret tt
demandᴾ (pairᴸ a b)     (pairᵖ p q) = demandᴺ a p >>=ᵀ λ _ → demandᴺ b q
demandᴾ (choiceᴾ i l r) (pairᵖ p q) = choice i (demandᴾ l (pairᵖ p q)) (demandᴾ r (pairᵖ p q))
demandᴾ failᴾ           (pairᵖ p q) = fail

demand : (τ : Ty) → Lifted τ → Part τ → Tree ⊤
demand nat         = demandᴺ
demand (nat ⊗ nat) = demandᴾ
demand (nat ⊗ (_ ⊗ _)) ()
demand ((_ ⊗ _) ⊗ _)   ()

-- One demand on each variable, the oldest first. One state goes through them.
demandᴱ : (Γ : Ctx) → Envᴸ Γ → Env Γ → Tree ⊤
demandᴱ ∅       γ       Δ       = ret tt
demandᴱ (Γ ▸ τ) (γ , t) (Δ , p) = demandᴱ Γ γ Δ >>=ᵀ λ _ → demand τ t p

-- `t` succeeds under `ω` exactly when `P` holds.
record Reads {A : Set} (ω : Decisions) (t : Tree A) (a : A) (P : Set) : Set where
  constructor reads
  field
    reached : P → follow ω t ≡ just a
    holds   : follow ω t ≡ just a → P
open Reads public

private
  absurd : {A : Set} {a : A} {P : Set} → nothing ≡ just a → P
  absurd e = ⊥-elim (nothing≢just e)

  -- A choice is the branch that is taken, on both sides.
  branches : {A B : Set} {ω : Decisions} (P : B → Set) (z : B) (i : ID) {l r : Tree A} {x y : B} {a : A} → (P z → ⊥)
           → Reads ω l a (P x) → Reads ω r a (P y) → Reads ω (choice i l r) a (P (pick (decided i ω) z x y))
  branches {ω = ω} P z i {l} {r} {x} {y} {a} n f g = reads (into (decided i ω)) (out-of (decided i ω))
    where
    into : (m : Maybe Bool) → P (pick m z x y) → pick m nothing (follow ω l) (follow ω r) ≡ just a
    into nothing      p = ⊥-elim (n p)
    into (just false) p = reached f p
    into (just true)  p = reached g p
    out-of : (m : Maybe Bool) → pick m nothing (follow ω l) (follow ω r) ≡ just a → P (pick m z x y)
    out-of nothing      e = absurd e
    out-of (just false) e = holds f e
    out-of (just true)  e = holds g e

  in-turn : {A B : Set} {ω : Decisions} {t : Tree A} {k : A → Tree B} {a : A} {b : B} {P Q : Set}
       → ((x : A) → follow ω t ≡ just x → x ≡ a)
       → Reads ω t a P → Reads ω (k a) b Q → Reads ω (t >>=ᵀ k) b (P × Q)
  in-turn {ω = ω} {t} {k} {a} {b} one f g = reads (λ { (p , q) → trans (follow-then ω t k (reached f p)) (reached g q) }) back
    where
    back : follow ω (t >>=ᵀ k) ≡ just b → _
    back e with follow-first ω t k e
    ... | x , u , v = holds f (subst (λ x → follow ω t ≡ just x) (one x u) u) , holds g (subst (λ x → follow ω (k x) ≡ just b) (one x u) v)

  only-tt : {P : ⊤ → Set} (x : ⊤) → P x → x ≡ tt
  only-tt x _ = refl

reads-demandᴺ : (ω : Decisions) (t : Natᴸ) (p : Natᵖ) → Reads ω (demandᴺ t p) tt (p ⊑ᴺ readᴺ ω t)
reads-demandᴺ ω t               ⊥ᵖ       = reads (λ _ → refl) (λ _ → tt)
reads-demandᴺ ω zeroᴸ           zeroᵖ    = reads (λ _ → refl) (λ _ → tt)
reads-demandᴺ ω zeroᴸ           (sucᵖ p) = reads (λ ()) absurd
reads-demandᴺ ω (sucᴸ t)        zeroᵖ    = reads (λ ()) absurd
reads-demandᴺ ω (sucᴸ t)        (sucᵖ p) = reads (reached (reads-demandᴺ ω t p)) (holds (reads-demandᴺ ω t p))
reads-demandᴺ ω (choiceᴺ i l r) zeroᵖ    = branches (zeroᵖ ⊑ᴺ_) ⊥ᵖ i (λ ()) (reads-demandᴺ ω l zeroᵖ) (reads-demandᴺ ω r zeroᵖ)
reads-demandᴺ ω (choiceᴺ i l r) (sucᵖ p) = branches (sucᵖ p ⊑ᴺ_) ⊥ᵖ i (λ ()) (reads-demandᴺ ω l (sucᵖ p)) (reads-demandᴺ ω r (sucᵖ p))
reads-demandᴺ ω failᴺ           zeroᵖ    = reads (λ ()) absurd
reads-demandᴺ ω failᴺ           (sucᵖ p) = reads (λ ()) absurd

reads-demandᴾ : (ω : Decisions) (t : Pairᴸ) (p : Part (nat ⊗ nat)) → Reads ω (demandᴾ t p) tt (AtMost (nat ⊗ nat) p (readᴾ ω t))
reads-demandᴾ ω t               none        = reads (λ _ → refl) (λ _ → tt)
reads-demandᴾ ω (pairᴸ a b)     (pairᵖ p q) = in-turn {t = demandᴺ a p} only-tt (reads-demandᴺ ω a p) (reads-demandᴺ ω b q)
reads-demandᴾ ω (choiceᴾ i l r) (pairᵖ p q) =
  branches (AtMost (nat ⊗ nat) (pairᵖ p q)) none i (λ ()) (reads-demandᴾ ω l (pairᵖ p q)) (reads-demandᴾ ω r (pairᵖ p q))
reads-demandᴾ ω failᴾ           (pairᵖ p q) = reads (λ ()) absurd

reads-demand : (τ : Ty) (ω : Decisions) (t : Lifted τ) (p : Part τ) → Reads ω (demand τ t p) tt (AtMost τ p (read τ ω t))
reads-demand nat         = reads-demandᴺ
reads-demand (nat ⊗ nat) = reads-demandᴾ
reads-demand (nat ⊗ (_ ⊗ _)) ω ()
reads-demand ((_ ⊗ _) ⊗ _)   ω ()

reads-two : (σ τ : Ty) (ω : Decisions) (t : Lifted σ) (u : Lifted τ) (p : Part σ) (q : Part τ)
          → Reads ω (demand σ t p >>=ᵀ λ _ → demand τ u q) tt (AtMost σ p (read σ ω t) × AtMost τ q (read τ ω u))
reads-two σ τ ω t u p q = in-turn {t = demand σ t p} only-tt (reads-demand σ ω t p) (reads-demand τ ω u q)

reads-env : (Γ : Ctx) (ω : Decisions) (γ : Envᴸ Γ) (Δ : Env Γ) → Reads ω (demandᴱ Γ γ Δ) tt (AtMostᴱ Γ Δ (readᴱ Γ ω γ))
reads-env ∅       ω γ       Δ       = reads (λ _ → refl) (λ _ → tt)
reads-env (Γ ▸ τ) ω (γ , t) (Δ , p) = in-turn {t = demandᴱ Γ γ Δ} only-tt (reads-env Γ ω γ Δ) (reads-demand τ ω t p)

------------------------------------------------------------------------
-- The generated observers demand all of a value

private
  -- A number that is read to its end is known.
  whole-one : (m n : Nat) (p : Natᵖ) → wholeᴺ m ⊑ᴺ p → wholeᴺ n ⊑ᴺ p → m ≡ n
  whole-one zero    zero    p        a b = refl
  whole-one (suc m) (suc n) (sucᵖ p) a b = cong suc (whole-one m n p a b)
  whole-one zero    (suc n) ⊥ᵖ       ()
  whole-one zero    (suc n) zeroᵖ    a ()
  whole-one zero    (suc n) (sucᵖ p) ()
  whole-one (suc m) zero    ⊥ᵖ       ()
  whole-one (suc m) zero    zeroᵖ    ()
  whole-one (suc m) zero    (sucᵖ p) a ()
  whole-one (suc m) (suc n) ⊥ᵖ       ()
  whole-one (suc m) (suc n) zeroᵖ    ()

  just≡ : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just≡ {a = a} = cong (λ { nothing → a ; (just x) → x })

  not-⊥ : (n : Nat) → wholeᴺ n ⊑ᴺ ⊥ᵖ → ⊥
  not-⊥ zero    ()
  not-⊥ (suc n) ()

reads-numeral : (ω : Decisions) (t : Natᴸ) (n : Nat) → Reads ω (observeNat t) n (wholeᴺ n ⊑ᴺ readᴺ ω t)
reads-numeral ω zeroᴸ    zero    = reads (λ _ → refl) (λ _ → tt)
reads-numeral ω zeroᴸ    (suc n) = reads (λ ()) (λ e → ⊥-elim (subst (λ { zero → ⊤ ; (suc _) → ⊥ }) (just≡ e) tt))
reads-numeral ω failᴺ    n       = reads (⊥-elim ∘ not-⊥ n) absurd
reads-numeral ω (choiceᴺ i l r) n = branches (wholeᴺ n ⊑ᴺ_) ⊥ᵖ i (not-⊥ n) (reads-numeral ω l n) (reads-numeral ω r n)
reads-numeral ω (sucᴸ t) zero    = reads (λ ()) λ e → let m , _ , f = follow-first ω (observeNat t) _ e in
  ⊥-elim (subst (λ { zero → ⊥ ; (suc _) → ⊤ }) (just≡ f) tt)
reads-numeral ω (sucᴸ t) (suc n) = reads (λ b → follow-then ω (observeNat t) _ (reached (reads-numeral ω t n) b)) λ e →
  let m , g , f = follow-first ω (observeNat t) _ e in
  holds (reads-numeral ω t n) (subst (λ x → follow ω (observeNat t) ≡ just x) (cong (λ { zero → zero ; (suc x) → x }) (just≡ f)) g)

reads-pair : (ω : Decisions) (t : Pairᴸ) (v : Nat × Nat) → Reads ω (observePair t) v (AtMost (nat ⊗ nat) (whole (nat ⊗ nat) v) (readᴾ ω t))
reads-pair ω (choiceᴾ i l r) v = branches (AtMost (nat ⊗ nat) (whole (nat ⊗ nat) v)) none i (λ ()) (reads-pair ω l v) (reads-pair ω r v)
reads-pair ω failᴾ           v = reads (λ ()) absurd
reads-pair ω (pairᴸ a b)     (m , n) = reads
  (λ { (p , q) → trans (follow-then ω (observeNat a) _ (reached (reads-numeral ω a m) p)) (follow-then ω (observeNat b) _ (reached (reads-numeral ω b n) q)) })
  back
  where
  back : follow ω (observePair (pairᴸ a b)) ≡ just (m , n) → (wholeᴺ m ⊑ᴺ readᴺ ω a) × (wholeᴺ n ⊑ᴺ readᴺ ω b)
  back e with follow-first ω (observeNat a) _ e
  ... | x , f , e′ with follow-first ω (observeNat b) _ e′
  ... | y , g , h = holds (reads-numeral ω a m) (subst (λ x → follow ω (observeNat a) ≡ just x) (cong fst (just≡ h)) f)
                  , holds (reads-numeral ω b n) (subst (λ y → follow ω (observeNat b) ≡ just y) (cong snd (just≡ h)) g)

reads-observe : (τ : Ty) (ω : Decisions) (t : Lifted τ) (v : Val τ) → Reads ω (observe τ t) v (AtMost τ (whole τ v) (read τ ω t))
reads-observe nat         = reads-numeral
reads-observe (nat ⊗ nat) = reads-pair
reads-observe (nat ⊗ (_ ⊗ _)) ω ()
reads-observe ((_ ⊗ _) ⊗ _)   ω ()

------------------------------------------------------------------------
-- A demand asks only for identities of its value

demand-holdsᴺ : (i : ID) (t : Natᴸ) (p : Natᵖ) → i occurs-in demandᴺ t p → insideᴺ i t
demand-holdsᴺ i (sucᴸ t)        (sucᵖ p) o = demand-holdsᴺ i t p o
demand-holdsᴺ i zeroᴸ           ⊥ᵖ       ()
demand-holdsᴺ i (sucᴸ t)        ⊥ᵖ       ()
demand-holdsᴺ i (choiceᴺ j l r) ⊥ᵖ       ()
demand-holdsᴺ i failᴺ           ⊥ᵖ       ()
demand-holdsᴺ i zeroᴸ           zeroᵖ    ()
demand-holdsᴺ i zeroᴸ           (sucᵖ p) ()
demand-holdsᴺ i (sucᴸ t)        zeroᵖ    ()
demand-holdsᴺ i failᴺ           zeroᵖ    ()
demand-holdsᴺ i failᴺ           (sucᵖ p) ()
demand-holdsᴺ i (choiceᴺ j l r) zeroᵖ    (inl e)       = inl e
demand-holdsᴺ i (choiceᴺ j l r) zeroᵖ    (inr (inl o)) = inr (inl (demand-holdsᴺ i l zeroᵖ o))
demand-holdsᴺ i (choiceᴺ j l r) zeroᵖ    (inr (inr o)) = inr (inr (demand-holdsᴺ i r zeroᵖ o))
demand-holdsᴺ i (choiceᴺ j l r) (sucᵖ p) (inl e)       = inl e
demand-holdsᴺ i (choiceᴺ j l r) (sucᵖ p) (inr (inl o)) = inr (inl (demand-holdsᴺ i l (sucᵖ p) o))
demand-holdsᴺ i (choiceᴺ j l r) (sucᵖ p) (inr (inr o)) = inr (inr (demand-holdsᴺ i r (sucᵖ p) o))

demand-holdsᴾ : (i : ID) (t : Pairᴸ) (p : Part (nat ⊗ nat)) → i occurs-in demandᴾ t p → insideᴾ i t
demand-holdsᴾ i (pairᴸ a b)     none        ()
demand-holdsᴾ i (choiceᴾ j l r) none        ()
demand-holdsᴾ i failᴾ           none        ()
demand-holdsᴾ i failᴾ           (pairᵖ p q) ()
demand-holdsᴾ i (choiceᴾ j l r) (pairᵖ p q) (inl e)       = inl e
demand-holdsᴾ i (choiceᴾ j l r) (pairᵖ p q) (inr (inl o)) = inr (inl (demand-holdsᴾ i l (pairᵖ p q) o))
demand-holdsᴾ i (choiceᴾ j l r) (pairᵖ p q) (inr (inr o)) = inr (inr (demand-holdsᴾ i r (pairᵖ p q) o))
demand-holdsᴾ i (pairᴸ a b)     (pairᵖ p q) o with occurs-then i (demandᴺ a p) _ o
... | inl x       = inl (demand-holdsᴺ i a p x)
... | inr (_ , x) = inr (demand-holdsᴺ i b q x)

demand-holds : (τ : Ty) (i : ID) (t : Lifted τ) (p : Part τ) → i occurs-in demand τ t p → Inside τ i t
demand-holds nat         = demand-holdsᴺ
demand-holds (nat ⊗ nat) = demand-holdsᴾ
demand-holds (nat ⊗ (_ ⊗ _)) i ()
demand-holds ((_ ⊗ _) ⊗ _)   i ()

env-holds : (Γ : Ctx) (i : ID) (γ : Envᴸ Γ) (Δ : Env Γ) → i occurs-in demandᴱ Γ γ Δ → Insideᴱ Γ i γ
env-holds ∅       i γ       Δ       ()
env-holds (Γ ▸ τ) i (γ , t) (Δ , p) o with occurs-then i (demandᴱ Γ γ Δ) _ o
... | inl x       = inl (env-holds Γ i γ Δ x)
... | inr (_ , x) = inr (demand-holds τ i t p x)

------------------------------------------------------------------------
-- The order in which two values are asked is of no account. The final lists may
-- differ, and every lookup in them agrees. The two values may share choices.

tt-prop : {x y : ⊤} → Prop (x ≡ y)
tt-prop = unique λ _ _ → yes refl

any-order : (σ τ : Ty) (t : Lifted σ) (u : Lifted τ) (p : Part σ) (q : Part τ) (δ : Decisions)
          → Corresponds δ (demand σ t p >>=ᵀ λ _ → demand τ u q) tt (demand τ u q >>=ᵀ λ _ → demand σ t p) tt
any-order σ τ t u p q = same-reading tt-prop tt-prop (demand σ t p >>=ᵀ λ _ → demand τ u q) (demand τ u q >>=ᵀ λ _ → demand σ t p)
  (λ ω e → let a , b = holds (reads-two σ τ ω t u p q) e in reached (reads-two τ σ ω u t q p) (b , a))
  (λ ω e → let b , a = holds (reads-two τ σ ω u t q p) e in reached (reads-two σ τ ω t u p q) (a , b))

-- Two demands on one value are one demand, for the joint part, at every type. This is
-- `shared-demand` of Link.Runs without its condition that the final lists are equal.
one-demand : (τ : Ty) (t : Lifted τ) (p q r : Part τ) → AtMost τ p r → AtMost τ q r → (δ : Decisions)
           → Corresponds δ (demand τ t p >>=ᵀ λ _ → demand τ t q) tt (demand τ t (joinᵖ τ p q)) tt
one-demand τ t p q r x y = same-reading tt-prop tt-prop (demand τ t p >>=ᵀ λ _ → demand τ t q) (demand τ t (joinᵖ τ p q))
  (λ ω e → let a , b = holds (reads-two τ τ ω t t p q) e in reached (reads-demand τ ω t _) (join-least τ p q _ a b))
  (λ ω e → let j = holds (reads-demand τ ω t _) e in reached (reads-two τ τ ω t t p q)
    (atMost-trans τ _ _ _ (join-left τ p q r x y) j , atMost-trans τ _ _ _ (join-right τ p q r x y) j))
