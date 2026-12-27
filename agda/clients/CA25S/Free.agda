{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25S, one store. A row of the store gives a name and its free form the same bit. The
-- names in free forms are open in the store, and every choice of bits for the open names has a
-- row. So no name in a free form can be spared, and no two of them are tied. On a row of the store
-- the clauses on free names, with the private literals that are asked for, say what the clauses
-- said.
module CA25S.Free where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13H.Brute using (same ; passes ; passes-all)
open import CA13H.Language using (Var ; Val ; look ; Problem)
open import CA13H.Store using (Form ; Store ; In ; val ; top ; lower ; xor ; not)
open import CA15D.Answer using (older)
open import CA15D.Exact using (rest ; older-val ; lower-val)
open import CA19D.Counts using (look-skip)
open import CA19D.Spec using (skip)
open import CA21I.Count using (Clause ; _is_or_is_ ; common ; if-common ; own ; if-own ; own-is ; holds)
open import CA23I.Cases using (holds-all)
open import CA25S.Classes

------------------------------------------------------------------------
-- 1. Free forms

free-form-val : (j : Nat) (σ : Store j) (ω : Val j) → In j ω σ → (f : Form j) → val j ω (free-form j σ f) ≡ val j ω f
free-form-val zero    σ             ω       i       f = refl
free-form-val (suc j) (σ , just h)  (ω , b) (i , e) f = trans (older-val ω b (free-form j σ (lower j h (top j f)))) (trans (free-form-val j σ ω i (lower j h (top j f)))
  (trans (lower-val ω h f) (cong (λ b → val (suc j) (ω , b) f) (sym e))))
free-form-val (suc j) (σ , nothing) (ω , b) (i , _) (p , nothing)      = trans (older-val ω b (free-form j σ (p , nothing))) (free-form-val j σ ω i (p , nothing))
free-form-val (suc j) (σ , nothing) (ω , b) (i , _) (p , just (inl _)) = refl
free-form-val (suc j) (σ , nothing) (ω , b) (i , _) (p , just (inr x)) = trans (older-val ω b (free-form j σ (p , just x))) (free-form-val j σ ω i (p , just x))

-- An open name, and a form of open names
Open : (j : Nat) → Store j → Var j → Set
Open (suc j) (σ , d) (inl _) = d ≡ nothing
Open (suc j) (σ , d) (inr x) = Open j σ x

Settled : (j : Nat) → Store j → Form j → Set
Settled j σ (p , nothing) = ⊤
Settled j σ (p , just x)  = Open j σ x

private
  settled-older : (j : Nat) (σ : Store j) (d : Maybe (Form j)) (f : Form j) → Settled j σ f → Settled (suc j) (σ , d) (older f)
  settled-older j σ d (p , nothing) s = tt
  settled-older j σ d (p , just x)  s = s

free-form-settled : (j : Nat) (σ : Store j) (f : Form j) → Settled j σ (free-form j σ f)
free-form-settled zero    σ             (p , nothing)      = tt
free-form-settled zero    σ             (p , just ())
free-form-settled (suc j) (σ , just h)  f                  = settled-older j σ (just h) (free-form j σ (lower j h (top j f))) (free-form-settled j σ (lower j h (top j f)))
free-form-settled (suc j) (σ , nothing) (p , nothing)      = settled-older j σ nothing (free-form j σ (p , nothing)) (free-form-settled j σ (p , nothing))
free-form-settled (suc j) (σ , nothing) (p , just (inl _)) = refl
free-form-settled (suc j) (σ , nothing) (p , just (inr x)) = settled-older j σ nothing (free-form j σ (p , just x)) (free-form-settled j σ (p , just x))

-- The open names may have any bits.
row-with : (j : Nat) → Store j → (Var j → Bool) → Val j
row-with zero    σ             g = tt
row-with (suc j) (σ , just h)  g = let ω = row-with j σ (λ x → g (inr x)) in ω , val j ω h
row-with (suc j) (σ , nothing) g = row-with j σ (λ x → g (inr x)) , g (inl tt)

row-with-in : (j : Nat) (σ : Store j) (g : Var j → Bool) → In j (row-with j σ g) σ
row-with-in zero    σ             g = tt
row-with-in (suc j) (σ , just h)  g = row-with-in j σ _ , refl
row-with-in (suc j) (σ , nothing) g = row-with-in j σ _ , tt

any-bits : (j : Nat) (σ : Store j) (g : Var j → Bool) (x : Var j) → Open j σ x → look j (row-with j σ g) x ≡ g x
any-bits (suc j) (σ , just h)  g (inl _) ()
any-bits (suc j) (σ , nothing) g (inl _) o = refl
any-bits (suc j) (σ , just h)  g (inr x) o = any-bits j σ _ x o
any-bits (suc j) (σ , nothing) g (inr x) o = any-bits j σ _ x o

------------------------------------------------------------------------
-- 2. The clauses, for one row

private
  &&-assoc : (a b c : Bool) → ((a && b) && c) ≡ (a && (b && c))
  &&-assoc true  b c = refl
  &&-assoc false b c = refl

  &&-swap : (a b c : Bool) → (a && (b && c)) ≡ (b && (a && c))
  &&-swap true  b     c = refl
  &&-swap false true  c = refl
  &&-swap false false c = refl

  -- "The turned bit is a" says "the bit is a turned".
  turn : (p b a : Bool) → same b (xor p a) ≡ same (xor p b) a
  turn false b     a     = refl
  turn true  true  true  = refl
  turn true  true  false = refl
  turn true  false true  = refl
  turn true  false false = refl

module _ (m : Nat) {j : Nat} (σ : Store j) (θ : Val (m + j)) (i : In j (rest m j θ) σ) where

  private
    N : Nat
    N = m + j

    private-true : Clause m j → Bool
    private-true c = passes N (own-is c (if-own c)) θ

    says-both : Parted m j → Bool
    says-both (ds , cs) = passes-all N ds θ && holds-all cs θ

    placed : (f : Form j) (c : Clause m j) (r : Parted m j) → val j (rest m j θ) f ≡ look N θ (skip m (common c)) → says-both (put-in f c r) ≡ (holds c θ && says-both r)
    placed (p , nothing) c (ds , cs) e = trans (known (same p (if-common c)))
      (cong (λ b → (same b (if-common c) || private-true c) && (passes-all N ds θ && holds-all cs θ)) e)
      where
      known : (b : Bool) → (passes-all N (if-fails b (own-is c (if-own c)) ds) θ && holds-all cs θ) ≡ ((b || private-true c) && (passes-all N ds θ && holds-all cs θ))
      known true  = refl
      known false = &&-assoc (private-true c) (passes-all N ds θ) (holds-all cs θ)
    placed (p , just x) c (ds , cs) e = trans (&&-swap (passes-all N ds θ) (holds (x is xor p (if-common c) or own c is if-own c) θ) (holds-all cs θ))
      (cong (λ b → (b || private-true c) && (passes-all N ds θ && holds-all cs θ))
        (trans (cong (λ b → same b (xor p (if-common c))) (look-skip m θ x)) (trans (turn p (look j (rest m j θ) x) (if-common c)) (cong (λ b → same b (if-common c)) e))))

  same-clauses : (cs : List (Clause m j)) → (passes-all N (fst (parted σ cs)) θ && holds-all (snd (parted σ cs)) θ) ≡ holds-all cs θ
  same-clauses []       = refl
  same-clauses (c ∷ cs) = trans (placed (free-form j σ (false , just (common c))) c (parted σ cs)
      (trans (free-form-val j σ (rest m j θ) i (false , just (common c))) (sym (look-skip m θ (common c)))))
    (cong (holds c θ &&_) (same-clauses cs))
