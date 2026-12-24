{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11E: what one occurrence costs. `price` follows a derivation and counts the
-- choices that were open when it met them. The search with fuel f returns exactly the
-- derivations whose price is at most f. `need` of CA10E is another number: the fuel
-- that finishes the whole tree, also where that brings no answer.
module CA11E.Price where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10B.Provider
open import CA10B.Reader
open import CA10E.Budgets
open import CA10E.Fuel

private variable
  A : Set
  v : A

------------------------------------------------------------------------
-- The price, by recursion on the derivation. No fuel and no search occur in it.

price  : (δ : Decisions) (t : Tree A) → Derivation δ t v → Nat
priceC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → DerivationC d δ i l r v → Nat
price δ (ret _)        e = zero
price δ (choice i l r) d = priceC (decided i δ) δ i l r d
priceC (just false) δ i l r d       = price δ l d
priceC (just true)  δ i l r d       = price δ r d
priceC nothing      δ i l r (inl a) = suc (price ((i , false) ∷ δ) l a)
priceC nothing      δ i l r (inr b) = suc (price ((i , true) ∷ δ) r b)

------------------------------------------------------------------------
-- What is returned was paid for

paid  : (f : Nat) (δ : Decisions) (t : Tree A) (x : v ∈ answers (search f δ t)) → price δ t (sound f δ t x) ≤ f
paidC : (d : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (x : v ∈ answers (searchC d f δ i l r))
      → priceC d δ i l r (soundC d f δ i l r x) ≤ f
paid f δ (ret _)        (inl e) = tt
paid f δ (choice i l r) x = paidC (decided i δ) f δ i l r x
paidC (just false) f       δ i l r x = paid f δ l x
paidC (just true)  f       δ i l r x = paid f δ r x
paidC nothing      (suc f) δ i l r x with ∈-++⁻ (answers (search f ((i , false) ∷ δ) l)) x
... | inl a = paid f _ l a
... | inr b = paid f _ r b

-- What can be paid for is returned, and the position reads back as that derivation.
bought  : (f : Nat) (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → price δ t d ≤ f
        → Σ (v ∈ answers (search f δ t)) λ x → sound f δ t x ≡ d
boughtC : (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC c δ i l r v) → priceC c δ i l r d ≤ f
        → Σ (v ∈ answers (searchC c f δ i l r)) λ x → soundC c f δ i l r x ≡ d
bought f δ (ret _)        d p = inl d , refl
bought f δ (choice i l r) d p = boughtC (decided i δ) f δ i l r d p
boughtC (just false) f       δ i l r d       p = bought f δ l d p
boughtC (just true)  f       δ i l r d       p = bought f δ r d p
boughtC nothing      (suc f) δ i l r (inl a) p = let x , e = bought f _ l a p in
  ∈-++ˡ L x , trans (cong (soundJ f δ i l r) (to-from (∈-++ L) (inl x))) (cong inl e)
  where L = answers (search f ((i , false) ∷ δ) l)
boughtC nothing      (suc f) δ i l r (inr b) p = let x , e = bought f _ r b p in
  ∈-++ʳ L x , trans (cong (soundJ f δ i l r) (to-from (∈-++ L) (inr x))) (cong inr e)
  where L = answers (search f ((i , false) ∷ δ) l)

-- The same two of the right-first search, by its own recursion.
paidᴿ  : (f : Nat) (δ : Decisions) (t : Tree A) (x : v ∈ answers (searchᴿ f δ t)) → price δ t (readᴿ f δ t x) ≤ f
paidCᴿ : (d : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (x : v ∈ answers (searchCᴿ d f δ i l r))
       → priceC d δ i l r (readCᴿ d f δ i l r x) ≤ f
paidᴿ f δ (ret _)        (inl e) = tt
paidᴿ f δ (choice i l r) x = paidCᴿ (decided i δ) f δ i l r x
paidCᴿ (just false) f       δ i l r x = paidᴿ f δ l x
paidCᴿ (just true)  f       δ i l r x = paidᴿ f δ r x
paidCᴿ nothing      (suc f) δ i l r x with ∈-++⁻ (answers (searchᴿ f ((i , true) ∷ δ) r)) x
... | inl b = paidᴿ f _ r b
... | inr a = paidᴿ f _ l a

boughtᴿ  : (f : Nat) (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → price δ t d ≤ f
         → Σ (v ∈ answers (searchᴿ f δ t)) λ x → readᴿ f δ t x ≡ d
boughtCᴿ : (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC c δ i l r v) → priceC c δ i l r d ≤ f
         → Σ (v ∈ answers (searchCᴿ c f δ i l r)) λ x → readCᴿ c f δ i l r x ≡ d
boughtᴿ f δ (ret _)        d p = inl d , refl
boughtᴿ f δ (choice i l r) d p = boughtCᴿ (decided i δ) f δ i l r d p
boughtCᴿ (just false) f       δ i l r d       p = boughtᴿ f δ l d p
boughtCᴿ (just true)  f       δ i l r d       p = boughtᴿ f δ r d p
boughtCᴿ nothing      (suc f) δ i l r (inl a) p = let x , e = boughtᴿ f _ l a p in
  ∈-++ʳ R x , trans (cong (readJᴿ f δ i l r) (to-from (∈-++ R) (inr x))) (cong inl e)
  where R = answers (searchᴿ f ((i , true) ∷ δ) r)
boughtCᴿ nothing      (suc f) δ i l r (inr b) p = let x , e = boughtᴿ f _ r b p in
  ∈-++ˡ R x , trans (cong (readJᴿ f δ i l r) (to-from (∈-++ R) (inl x))) (cong inr e)
  where R = answers (searchᴿ f ((i , true) ∷ δ) r)

------------------------------------------------------------------------
-- The whole tree: no derivation costs more than `need`. The converse fails
-- (Controls.all-there), so prices don't tell when a search is exhausted.

price≤need : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → price δ t d ≤ need δ t
price≤need δ t d = let x , e = complete (searched δ t) (need δ t) (enough _ δ t (≤-refl (need δ t))) d in
  subst (λ d → price δ t d ≤ need δ t) e (paid (need δ t) δ t x)

------------------------------------------------------------------------
-- What follows for any provider with a price for each derivation

≤-prop : (m n : Nat) (p q : m ≤ n) → p ≡ q
≤-prop zero    n       p q = refl
≤-prop (suc m) (suc n) p q = ≤-prop m n p q

≤-antisym : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
≤-antisym zero    zero    p q = refl
≤-antisym (suc m) (suc n) p q = cong suc (≤-antisym m n p q)

record Priced {A : Set} {D : A → Set} (P : Provider D) (cost : (v : A) → D v → Nat) : Set where
  field
    pays : (f : Nat) {v : A} (x : v ∈ answers (at P f)) → cost v (read P f x) ≤ f
    buys : (f : Nat) {v : A} (d : D v) → cost v d ≤ f → Σ (v ∈ answers (at P f)) λ x → read P f x ≡ d
open Priced public

searched-priced : (δ : Decisions) (t : Tree A) → Priced (searched δ t) (λ _ → price δ t)
searched-priced δ t = record { pays = λ f → paid f δ t ; buys = λ f → bought f δ t }

module _ {A : Set} {D : A → Set} {P : Provider D} {cost : (v : A) → D v → Nat} (c : Priced P cost) where

  -- In the image of the reader exactly when the price is within the fuel.
  returned→paid : (f : Nat) {v : A} (d : D v) → Σ (v ∈ answers (at P f)) (λ x → read P f x ≡ d) → cost v d ≤ f
  returned→paid f {v} d (x , e) = subst (λ d → cost v d ≤ f) e (pays c f x)

  -- And at one position only.
  one-position : (f : Nat) {v : A} (d : D v) (x y : v ∈ answers (at P f)) → read P f x ≡ d → read P f y ≡ d → x ≡ y
  one-position f d x y p q = distinct P f x y (trans p (sym q))

  -- So the positions are the derivations that can be paid for, after a cut too. The map is the reader.
  admitted : (f : Nat) {v : A} → v ∈ answers (at P f) ≅ Σ (D v) λ d → cost v d ≤ f
  admitted f {v} = iso (λ x → read P f x , pays c f x) (λ { (d , p) → fst (buys c f d p) })
    (λ x → let y , e = buys c f (read P f x) (pays c f x) in distinct P f y x e)
    (λ { (d , p) → let x , e = buys c f d p in same e (pays c f x) p })
    where
    same : {d d′ : D v} → d ≡ d′ → (p : cost v d ≤ f) (q : cost v d′ ≤ f) → _≡_ {A = Σ (D v) λ d → cost v d ≤ f} (d , p) (d′ , q)
    same {d} refl p q = cong (d ,_) (≤-prop (cost v d) f p q)

  -- The price is the least fuel that returns the derivation, so the provider determines it.
  price-determined : {cost′ : (v : A) → D v → Nat} → Priced P cost′ → {v : A} (d : D v) → cost v d ≡ cost′ v d
  price-determined {cost′} c′ {v} d = ≤-antisym (cost v d) (cost′ v d)
    (returned→paid (cost′ v d) d (buys c′ (cost′ v d) d (≤-refl (cost′ v d))))
    (let x , e = buys c (cost v d) d (≤-refl (cost v d)) in subst (λ d → cost′ v d ≤ cost v _) e (pays c′ (cost v d) x))

  -- CA10E's first premise about two budgets.
  priced→nested : Nested P
  priced→nested n m p {v} x = buys c m (read P n x) (≤-trans (cost v (read P n x)) n m (pays c n x) p)

-- Two providers with one price return the same occurrences at every fuel, in whatever order.
module _ {A : Set} {D : A → Set} {P Q : Provider D} {cost : (v : A) → D v → Nat} (c : Priced P cost) (c′ : Priced Q cost) where

  same-occurrences : (f : Nat) {v : A} → v ∈ answers (at P f) ≅ v ∈ answers (at Q f)
  same-occurrences f = admitted c f ∘≅ iso (from (admitted c′ f)) (to (admitted c′ f)) (to-from (admitted c′ f)) (from-to (admitted c′ f))

  same-occurrences-read : (f : Nat) {v : A} (x : v ∈ answers (at P f)) → read Q f (to (same-occurrences f) x) ≡ read P f x
  same-occurrences-read f x = snd (buys c′ f (read P f x) (pays c f x))

searchedᴿ : (δ : Decisions) (t : Tree A) → Provider (Derivation δ t)
searchedᴿ δ t = record
  { at       = λ n → searchᴿ n δ t
  ; read     = λ n → readᴿ n δ t
  ; distinct = λ n → read-onceᴿ n δ t
  ; complete = λ n e d → from (exactᴿ n δ t e) d , trans (sym (exact-readᴿ n δ t e _)) (to-from (exactᴿ n δ t e) d)
  }

searchedᴿ-priced : (δ : Decisions) (t : Tree A) → Priced (searchedᴿ δ t) (λ _ → price δ t)
searchedᴿ-priced δ t = record { pays = λ f → paidᴿ f δ t ; buys = λ f → boughtᴿ f δ t }

------------------------------------------------------------------------
-- Through one fixed name for each derivation

module _ {A : Set} {D E : A → Set} {P : Provider D} {cost : (v : A) → D v → Nat} (name : (v : A) → D v ≅ E v) where

  renamed-cost : (v : A) → E v → Nat
  renamed-cost v e = cost v (from (name v) e)

  renamed-priced : Priced P cost → Priced (renamed P name) renamed-cost
  renamed-priced c = record
    { pays = λ f {v} x → subst (λ d → cost v d ≤ f) (sym (from-to (name v) (read P f x))) (pays c f x)
    ; buys = λ f {v} e p → let x , r = buys c f (from (name v) e) p in x , trans (cong (to (name v)) r) (to-from (name v) e)
    }
