{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22L: what a decision does to the price of a list of keys, `opens`. The price is
-- the number of listed keys that are still open. If each key is listed once, deciding an
-- open key takes one off if it is listed, and nothing if it isn't.
module CA22L.Cost where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ID; Decisions; decided; sameID)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Assignments using (same-key; key-itself; newest-decided)
open import CA15E.Prune using (opens; if-open)
open import CA18B.Hints using (size; key; unknown-of; among)
open import CA18B.Justified using (Known-key; unknown-right)
open import CA19F.Program using (distinct; unless-there)

price : List ID → Decisions → Nat
price js δ = opens (size js) (key js) δ

-- No key is listed again behind itself.
Once : List ID → Set
Once []       = ⊤
Once (j ∷ js) = (unknown-of js j ≡ nothing) × Once js

distinct-once : (is : List ID) → Once (distinct is)
distinct-once []       = tt
distinct-once (i ∷ is) = by (unknown-of (distinct is) i) refl
  where
  by : (m : Maybe (Unknown (size (distinct is)))) → unknown-of (distinct is) i ≡ m → Once (unless-there m i (distinct is))
  by nothing  e = e , distinct-once is
  by (just _) e = distinct-once is

-- Before any decision every key is open, and that takes no comparison.
price-at-first : (js : List ID) → price js [] ≡ size js
price-at-first []       = refl
price-at-first (_ ∷ js) = cong suc (price-at-first js)

module _ (i : ID) (b : Bool) (δ : Decisions) where

  private
    δ′ = (i , b) ∷ δ

    other : (j : ID) → sameID j i ≡ false → decided j δ′ ≡ decided j δ
    other j e with sameID j i
    other j e  | false = refl
    other j () | true

    among-none : (j : ID) (js : List ID) (c : Bool) (m : Maybe (Unknown (size js))) → among j js c m ≡ nothing → (c ≡ false) × (m ≡ nothing)
    among-none j js true  m        ()
    among-none j js false nothing  _ = refl , refl
    among-none j js false (just _) ()

    after-if : (d : Maybe Bool) (a : Nat) → if-open d (suc a) ≡ suc (if-open d a)
    after-if nothing  a = refl
    after-if (just _) a = refl

  -- A key outside the list
  price-other : (js : List ID) → unknown-of js i ≡ nothing → price js δ′ ≡ price js δ
  price-other []       _ = refl
  price-other (j ∷ js) e = let c , m = among-none j js (sameID j i) (unknown-of js i) e in
    trans (cong (λ d → if-open d (price js δ′)) (other j c)) (cong (if-open (decided j δ)) (price-other js m))

  -- A key in it
  price-listed : (js : List ID) → Once js → decided i δ ≡ nothing → Known-key js i → price js δ ≡ suc (price js δ′)
  price-listed (j ∷ js) (n , once) o k = by (sameID j i) refl k
    where
    not-both : {c : Bool} → c ≡ true → c ≡ false → ⊥
    not-both refl ()
    here-it-is : j ≡ i → if-open (decided j δ) (price js δ) ≡ suc (if-open (decided j δ′) (price js δ′))
    here-it-is refl = trans (cong (λ d → if-open d (price js δ)) o)
      (cong suc (trans (sym (price-other js n)) (cong (λ d → if-open d (price js δ′)) (sym (newest-decided i b δ)))))
    by : (c : Bool) → sameID j i ≡ c → Known-key (j ∷ js) i → if-open (decided j δ) (price js δ) ≡ suc (if-open (decided j δ′) (price js δ′))
    by true  e _           = here-it-is (same-key j i e)
    by false e (inl _ , p) = ⊥-elim (not-both (subst (λ i → sameID j i ≡ true) p (key-itself j)) e)
    by false e (inr x , p) = trans (cong (if-open (decided j δ)) (price-listed js once o (x , p)))
      (trans (after-if (decided j δ) (price js δ′)) (cong (λ d → suc (if-open d (price js δ′))) (sym (other j e))))

------------------------------------------------------------------------
-- The rule as a program: the price along a path, one decision after the other, where
-- `δ` has the last one first.

less-if : {A : Set} → Maybe A → Nat → Nat
less-if nothing  c       = c
less-if (just _) zero    = zero
less-if (just _) (suc c) = c

carried-price : List ID → Decisions → Nat
carried-price js []            = size js
carried-price js ((i , _) ∷ δ) = less-if (unknown-of js i) (carried-price js δ)

-- A path decides only keys that are open.
Path : Decisions → Set
Path []            = ⊤
Path ((i , _) ∷ δ) = (decided i δ ≡ nothing) × Path δ

carried-right : (js : List ID) → Once js → (δ : Decisions) → Path δ → carried-price js δ ≡ price js δ
carried-right js once []            _       = sym (price-at-first js)
carried-right js once ((i , b) ∷ δ) (o , p) = by (unknown-of js i) refl
  where
  by : (m : Maybe (Unknown (size js))) → unknown-of js i ≡ m → less-if m (carried-price js δ) ≡ price js ((i , b) ∷ δ)
  by nothing  e = trans (carried-right js once δ p) (sym (price-other i b δ js e))
  by (just x) e = trans (cong (less-if (just x)) (trans (carried-right js once δ p) (price-listed i b δ js once o (x , unknown-right js i x e)))) refl
