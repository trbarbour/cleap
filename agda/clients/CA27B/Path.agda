{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27B, any tree: the keys that one path asks for, and what a search that ends must
-- have paid for them. The path is that of an assignment of bits to keys. A search pays one
-- unit of fuel for each open key on a path. So if the path asks for every open key of a
-- list, a search that ends has fuel for all of them.
module CA27B.Path where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import CA15E.Assignments using (Assignment; Agrees; same-key; key-itself; newest-decided; kept; agrees-more)
open import CA15E.Prune using (if-open)
open import CA18B.Hints using (unknown-of)
open import CA18B.Justified using (Known-key; unknown-right)
open import CA22L.Cost using (price; Once; price-listed; price-other)

private variable
  A : Set

Open Shut : Decisions → ID → Set
Open δ i = decided i δ ≡ nothing
Shut δ i = Open δ i → ⊥

-- The path of `e` through the tree comes to a choice with this key.
Asks  : Assignment → Tree A → ID → Set
AsksC : Bool → Assignment → Tree A → Tree A → ID → Set
Asks e (ret _)        i = ⊥
Asks e (choice j l r) i = (j ≡ i) ⊎ AsksC (e j) e l r i
Asks e fail           i = ⊥
AsksC false e l r = Asks e l
AsksC true  e l r = Asks e r

Asks-all : Assignment → Decisions → Tree A → List ID → Set
Asks-all e δ T js = (i : ID) → Known-key js i → Open δ i → Asks e T i

private
  weaker : (a b : Nat) → a ≤ b → a ≤ suc b
  weaker zero    b       h = tt
  weaker (suc a) (suc b) h = weaker a b h

  none-open : (js : List ID) (δ : Decisions) → ((i : ID) → Known-key js i → Shut δ i) → price js δ ≡ 0
  none-open []       δ h = refl
  none-open (j ∷ js) δ h = by (decided j δ) (h j (inl tt , refl))
    where
    by : (d : Maybe Bool) → (d ≡ nothing → ⊥) → if-open d (price js δ) ≡ 0
    by (just _) _ = none-open js δ λ { i (x , p) → h i (inr x , p) }
    by nothing  n = ⊥-elim (n refl)

  -- One decision takes one key off the price at most.
  one-less : (js : List ID) → Once js → (i : ID) (b : Bool) (δ : Decisions) (m : Nat) → Open δ i → price js ((i , b) ∷ δ) ≤ m → price js δ ≤ suc m
  one-less js once i b δ m o h = by (unknown-of js i) refl
    where
    by : (c : Maybe _) → unknown-of js i ≡ c → price js δ ≤ suc m
    by (just x) e = subst (_≤ suc m) (sym (price-listed i b δ js once o (x , unknown-right js i x e))) h
    by nothing  e = weaker (price js δ) m (subst (_≤ m) (price-other i b δ js e) h)

  no-just : {b : Bool} → _≡_ {A = Maybe Bool} (just b) nothing → ⊥
  no-just ()

-- What a search that ends has paid
module _ (js : List ID) (once : Once js) (e : Assignment) where

  paid  : (m : Nat) (δ : Decisions) (T : Tree A) → Agrees δ e → Asks-all e δ T js → Exhausted (status (search m δ T)) → price js δ ≤ m
  paidC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ c → Agrees δ e
        → Asks-all e δ (choice i l r) js → Exhausted (status (searchC c m δ i l r)) → price js δ ≤ m
  paid m δ (ret _)        a h x = subst (_≤ m) (sym (none-open js δ h)) tt
  paid m δ (choice i l r) a h x = paidC (decided i δ) m δ i l r refl a h x
  paid m δ fail           a h x = subst (_≤ m) (sym (none-open js δ h)) tt
  paidC (just b) m δ i l r o a h x = by b (a i b o) o x
    where
    -- The key is decided, so it isn't one that is still to be asked for.
    on : (c : Bool) → e i ≡ c → decided i δ ≡ just c → (T : Tree A) → ((j : ID) → AsksC c e l r j → Asks e T j) → Asks-all e δ T js
    on c p o T to j k n = skip (h j k n)
      where
      skip : (i ≡ j) ⊎ AsksC (e i) e l r j → Asks e T j
      skip (inl refl) = ⊥-elim (no-just (trans (sym o) n))
      skip (inr q)    = to j (subst (λ c → AsksC c e l r j) p q)
    by : (b : Bool) → e i ≡ b → decided i δ ≡ just b → Exhausted (status (searchC (just b) m δ i l r)) → price js δ ≤ m
    by false p o x = paid m δ l a (on false p o l λ _ q → q) x
    by true  p o x = paid m δ r a (on true  p o r λ _ q → q) x
  paidC nothing (suc m) δ i l r o a h x = one-less js once i (e i) δ m o (by (e i) refl (both-exhausted _ _ x))
    where
    left-open : (c : Bool) (j : ID) → Open ((i , c) ∷ δ) j → Open δ j × (i ≡ j → ⊥)
    left-open c j n = by-case (decided j δ) refl , λ { refl → no-just (trans (sym (newest-decided i c δ)) n) }
      where
      by-case : (d : Maybe Bool) → decided j δ ≡ d → decided j δ ≡ nothing
      by-case nothing  q = q
      by-case (just d) q = ⊥-elim (no-just (trans (sym (kept i c δ o j d q)) n))
    on : (c : Bool) → e i ≡ c → (T : Tree A) → ((j : ID) → AsksC c e l r j → Asks e T j) → Asks-all e ((i , c) ∷ δ) T js
    on c p T to j k n = let q , other = left-open c j n in skip other (h j k q)
      where
      skip : (i ≡ j → ⊥) → (i ≡ j) ⊎ AsksC (e i) e l r j → Asks e T j
      skip d (inl s) = ⊥-elim (d s)
      skip d (inr q) = to j (subst (λ c → AsksC c e l r j) p q)
    by : (b : Bool) → e i ≡ b → Exhausted (status (search m ((i , false) ∷ δ) l)) × Exhausted (status (search m ((i , true) ∷ δ) r)) → price js ((i , b) ∷ δ) ≤ m
    by false p (x , _) = paid m ((i , false) ∷ δ) l (subst (λ b → Agrees ((i , b) ∷ δ) e) p (agrees-more i δ e a)) (on false p l λ _ q → q) x
    by true  p (_ , y) = paid m ((i , true) ∷ δ)  r (subst (λ b → Agrees ((i , b) ∷ δ) e) p (agrees-more i δ e a)) (on true  p r λ _ q → q) y
