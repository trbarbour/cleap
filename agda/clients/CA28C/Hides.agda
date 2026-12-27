{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28C, the certificate, and what it is worth, for one row of choices with different
-- keys. `Hides δ is k i` says that the decision on k selected a value, that i comes later in
-- the row, and that i is still open. Then no continuation of the decisions asks for i, and an
-- ordinary search does the same whether i is decided or not. An open key without a certificate
-- is asked for by some continuation.
module CA28C.Hides where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Assignments using (Assignment; Agrees; same-key; key-itself; newest-decided)
open import CA15E.Prune using (if-open)
open import CA18B.Hints using (size; key)
open import CA18B.Justified using (Known-key)
open import CA27B.Numbers using (go-on; go-on-agrees; right-if-open)
open import CA27B.Path using (Open; Asks; AsksC)
open import CA28C.Price

Hides : Decisions → List ID → ID → ID → Set
Hides δ []       k i = ⊥
Hides δ (j ∷ js) k i = ((j ≡ k) × (decided k δ ≡ just false) × Known-key js i × Open δ i) ⊎ Hides δ js k i

------------------------------------------------------------------------
-- 1. Different keys

Fresh : ID → List ID → Set
Fresh i []       = ⊤
Fresh i (j ∷ js) = (sameID j i ≡ false) × Fresh i js

Apart : List ID → Set
Apart []       = ⊤
Apart (i ∷ is) = Fresh i is × Apart is

no-just : {b : Bool} → _≡_ {A = Maybe Bool} (just b) nothing → ⊥
no-just ()

private
  true-false : {b : Bool} → b ≡ true → b ≡ false → ⊥
  true-false refl ()

not-itself : (i : ID) (is : List ID) → Fresh i is → Known-key is i → ⊥
not-itself i (j ∷ js) (f , fs) (inl _ , p) = true-false (subst (λ i → sameID j i ≡ true) p (key-itself j)) f
not-itself i (j ∷ js) (f , fs) (inr x , p) = not-itself i js fs (x , p)

another : (j i : ID) (b : Bool) (δ : Decisions) → sameID j i ≡ false → decided j ((i , b) ∷ δ) ≡ decided j δ
another j i b δ e with sameID j i
another j i b δ e  | false = refl
another j i b δ () | true

------------------------------------------------------------------------
-- 2. No path asks for a hidden key.

module _ (e : Assignment) where

  known-asked : (is : List ID) (i : ID) → Asks e (rungs is) i → Known-key is i
  known-asked (j ∷ js) i (inl p) = inl tt , p
  known-asked (j ∷ js) i (inr q) = by (e j) q
    where
    by : (b : Bool) → AsksC b e (ret (suc (size js))) (rungs js) i → Known-key (j ∷ js) i
    by false ()
    by true  q = let x , p = known-asked js i q in inr x , p

later-known : (δ : Decisions) (is : List ID) (k i : ID) → Hides δ is k i → Known-key is i
later-known δ (j ∷ js) k i (inl (_ , _ , (x , p) , _)) = inr x , p
later-known δ (j ∷ js) k i (inr h) = let x , p = later-known δ js k i h in inr x , p

still-open : (δ : Decisions) (is : List ID) (k i : ID) → Hides δ is k i → Open δ i
still-open δ (j ∷ js) k i (inl (_ , _ , _ , o)) = o
still-open δ (j ∷ js) k i (inr h)               = still-open δ js k i h

never-asked : (δ : Decisions) (is : List ID) → Apart is → (k i : ID) → Hides δ is k i → (e : Assignment) → Agrees δ e → Asks e (rungs is) i → ⊥
never-asked δ (j ∷ js) (f , a) k i (inl (refl , s , l , _)) e g (inl refl) = not-itself j js f l
never-asked δ (j ∷ js) (f , a) k i (inl (refl , s , l , _)) e g (inr q)    = subst (λ b → AsksC b e (ret (suc (size js))) (rungs js) i) (g j false s) q
never-asked δ (j ∷ js) (f , a) k i (inr h) e g (inl refl) = not-itself j js f (later-known δ js k j h)
never-asked δ (j ∷ js) (f , a) k i (inr h) e g (inr q)    = by (e j) q
  where
  by : (b : Bool) → AsksC b e (ret (suc (size js))) (rungs js) i → ⊥
  by false ()
  by true  q = never-asked δ js a k i h e g q

-- The certificate is also necessary: an open key without one is asked for, by the path that
-- goes on wherever nothing is decided.
hidden-or-asked : (δ : Decisions) (is : List ID) (i : ID) → Known-key is i → Open δ i → (Σ ID λ k → Hides δ is k i) ⊎ Asks (go-on δ) (rungs is) i
hidden-or-asked δ (j ∷ js) i (inl _ , p) o = inr (inl p)
hidden-or-asked δ (j ∷ js) i (inr x , p) o = by (decided j δ) refl
  where
  T = rungs (j ∷ js)
  on : go-on δ j ≡ true → (Σ ID λ k → Hides δ (j ∷ js) k i) ⊎ Asks (go-on δ) T i
  on t = next (hidden-or-asked δ js i (x , p) o)
    where
    next : (Σ ID λ k → Hides δ js k i) ⊎ Asks (go-on δ) (rungs js) i → (Σ ID λ k → Hides δ (j ∷ js) k i) ⊎ Asks (go-on δ) T i
    next (inl (k , h)) = inl (k , inr h)
    next (inr q)       = inr (inr (subst (λ b → AsksC b (go-on δ) (ret (suc (size js))) (rungs js) i) (sym t) q))
  by : (d : Maybe Bool) → decided j δ ≡ d → (Σ ID λ k → Hides δ (j ∷ js) k i) ⊎ Asks (go-on δ) T i
  by (just false) s = inl (j , inl (refl , s , (x , p) , o))
  by (just true)  s = on (go-on-agrees δ j true s)
  by nothing      s = on (cong right-if-open s)

------------------------------------------------------------------------
-- 3. An ordinary search can't tell whether a hidden key is decided.

private
  -- Two lists of decisions that are alike up to the first selected value
  Alike : Decisions → Decisions → List ID → Set
  Alike δ γ []       = ⊤
  Alike δ γ (j ∷ js) = (decided j δ ≡ decided j γ) × ((decided j δ ≡ just false) ⊎ Alike δ γ js)

  alike-more : (δ γ : Decisions) (i : ID) (b : Bool) (js : List ID) → Fresh i js → Alike δ γ js → Alike ((i , b) ∷ δ) ((i , b) ∷ γ) js
  alike-more δ γ i b []       f       a       = tt
  alike-more δ γ i b (j ∷ js) (f , g) (p , q) = trans (another j i b δ f) (trans p (sym (another j i b γ f))) , by q
    where
    by : (decided j δ ≡ just false) ⊎ Alike δ γ js → (decided j ((i , b) ∷ δ) ≡ just false) ⊎ Alike ((i , b) ∷ δ) ((i , b) ∷ γ) js
    by (inl s) = inl (trans (another j i b δ f) s)
    by (inr a) = inr (alike-more δ γ i b js g a)

  alike-search : (m : Nat) (δ γ : Decisions) (is : List ID) → Apart is → Alike δ γ is → search m δ (rungs is) ≡ search m γ (rungs is)
  alike-search m δ γ []       _       _       = refl
  alike-search m δ γ (j ∷ js) (f , a) (p , q) = trans (by (decided j δ) refl m) (cong (λ d → searchC d m γ j (ret (suc (size js))) (rungs js)) p)
    where
    no-value : {A : Set} → decided j δ ≡ just false → {d : Maybe Bool} → decided j δ ≡ d → (d ≡ just false → A) → A
    no-value s refl f = f s
    rest : {d : Maybe Bool} → decided j δ ≡ d → (d ≡ just false → ⊥) → Alike δ γ js
    rest e n = pick q
      where
      pick : (decided j δ ≡ just false) ⊎ Alike δ γ js → Alike δ γ js
      pick (inl s) = ⊥-elim (no-value s e n)
      pick (inr a) = a
    by : (d : Maybe Bool) → decided j δ ≡ d → (m : Nat) → searchC d m δ j (ret (suc (size js))) (rungs js) ≡ searchC d m γ j (ret (suc (size js))) (rungs js)
    by (just false) e m       = refl
    by (just true)  e m       = alike-search m δ γ js a (rest e λ ())
    by nothing      e zero    = refl
    by nothing      e (suc m) = cong (join (search m ((j , false) ∷ δ) (ret (suc (size js)))))
      (alike-search m ((j , true) ∷ δ) ((j , true) ∷ γ) js a (alike-more δ γ j true js f (rest e λ ())))

  hidden-alike : (δ : Decisions) (is : List ID) → Apart is → (k i : ID) (b : Bool) → Hides δ is k i → Alike ((i , b) ∷ δ) δ is
  hidden-alike δ (j ∷ js) (f , a) k i b h = another j i b δ (differs (sameID j i) refl) , by h
    where
    in-rest : Hides δ (j ∷ js) k i → Known-key js i
    in-rest (inl (_ , _ , l , _)) = l
    in-rest (inr h)               = later-known δ js k i h
    differs : (c : Bool) → sameID j i ≡ c → sameID j i ≡ false
    differs false e = e
    differs true  e = ⊥-elim (not-itself j js f (subst (Known-key js) (sym (same-key j i e)) (in-rest h)))
    by : Hides δ (j ∷ js) k i → (decided j ((i , b) ∷ δ) ≡ just false) ⊎ Alike ((i , b) ∷ δ) δ js
    by (inl (refl , s , _)) = inl (trans (another j i b δ (differs (sameID j i) refl)) s)
    by (inr h)              = inr (hidden-alike δ js a k i b h)

-- The whole outcome is the same, at every fuel.
no-effect : (δ : Decisions) (is : List ID) → Apart is → (k i : ID) → Hides δ is k i → (b : Bool) (m : Nat) → search m ((i , b) ∷ δ) (rungs is) ≡ search m δ (rungs is)
no-effect δ is a k i h b m = alike-search m ((i , b) ∷ δ) δ is a (hidden-alike δ is a k i b h)
