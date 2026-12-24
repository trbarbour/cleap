{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10E, the search of Kics.Runtime with more fuel: for every tree and all
-- decisions that were made before it, nothing that was found is lost.
module CA10E.Fuel where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets

private variable
  A : Set
  v : A

------------------------------------------------------------------------
-- The reader, for one fuel

just-injective : {a b : A} → just a ≡ just b → a ≡ b
just-injective {a = a} = cong λ { nothing → a ; (just x) → x }

-- `find` gets a position back from what `sound` makes of it.
sound-injective : (n : Nat) (δ : Decisions) (t : Tree A) (x y : v ∈ answers (search n δ t))
                → sound n δ t x ≡ sound n δ t y → x ≡ y
sound-injective n δ t x y e =
  just-injective (trans (sym (find-sound n δ t x)) (trans (cong (find n δ t) e) (find-sound n δ t y)))

-- `exact` sends a position where `sound` does. (Search.Certificate has the same as
-- a private lemma.)
exact-sound  : (n : Nat) (δ : Decisions) (t : Tree A) (e : Exhausted (status (search n δ t)))
             → (x : v ∈ answers (search n δ t)) → to (exact n δ t e) x ≡ sound n δ t x
exact-soundC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (e : Exhausted (status (searchC d n δ i l r)))
             → (x : v ∈ answers (searchC d n δ i l r)) → to (exactC d n δ i l r e) x ≡ soundC d n δ i l r x
exact-sound n δ (ret w)        e (inl p) = refl
exact-sound n δ (choice i l r) e x = exact-soundC (decided i δ) n δ i l r e x
exact-soundC (just false) n       δ i l r e x = exact-sound n δ l e x
exact-soundC (just true)  n       δ i l r e x = exact-sound n δ r e x
exact-soundC nothing      (suc n) δ i l r e x with ∈-++⁻ (answers (search n ((i , false) ∷ δ) l)) x
... | inl a = cong inl (exact-sound n _ l _ a)
... | inr b = cong inr (exact-sound n _ r _ b)

searched : (δ : Decisions) (t : Tree A) → Provider (Derivation δ t)
searched δ t = record
  { at       = λ n → search n δ t
  ; read     = λ n → sound n δ t
  ; distinct = λ n → sound-injective n δ t
  ; complete = λ n e d → from (exact n δ t e) d , trans (sym (exact-sound n δ t e _)) (to-from (exact n δ t e) d)
  }

------------------------------------------------------------------------
-- More fuel: the old list is within the new one, in order

-- An open choice at fuel zero is the only place where a list grows. A choice that
-- is decided is followed at any fuel, so at zero too.
within  : (n m : Nat) → n ≤ m → (δ : Decisions) (t : Tree A) → Sub (answers (search n δ t)) (answers (search m δ t))
withinC : (d : Maybe Bool) (n m : Nat) → n ≤ m → (δ : Decisions) (i : ID) (l r : Tree A)
        → Sub (answers (searchC d n δ i l r)) (answers (searchC d m δ i l r))
within n m p δ (ret w)        = take done
within n m p δ (choice i l r) = withinC (decided i δ) n m p δ i l r
within n m p δ fail           = done
withinC (just false) n       m       p δ i l r = within n m p δ l
withinC (just true)  n       m       p δ i l r = within n m p δ r
withinC nothing      zero    m       p δ i l r = none _
withinC nothing      (suc n) (suc m) p δ i l r = within n m p ((i , false) ∷ δ) l ⊕ within n m p ((i , true) ∷ δ) r

-- Where a position goes, it stands for the same derivation.
within-reads  : (n m : Nat) (p : n ≤ m) (δ : Decisions) (t : Tree A) (x : v ∈ answers (search n δ t))
              → sound m δ t (place (within n m p δ t) x) ≡ sound n δ t x
within-readsC : (d : Maybe Bool) (n m : Nat) (p : n ≤ m) (δ : Decisions) (i : ID) (l r : Tree A) (x : v ∈ answers (searchC d n δ i l r))
              → soundC d m δ i l r (place (withinC d n m p δ i l r) x) ≡ soundC d n δ i l r x
within-reads n m p δ (ret w)        (inl e) = refl
within-reads n m p δ (choice i l r) x = within-readsC (decided i δ) n m p δ i l r x
within-readsC (just false) n       m       p δ i l r x = within-reads n m p δ l x
within-readsC (just true)  n       m       p δ i l r x = within-reads n m p δ r x
within-readsC nothing      (suc n) (suc m) p δ i l r x =
  trans (cong (soundJ m δ i l r) (place-⊕ left-in right-in x)) (sides (∈-++⁻ (answers (search n ((i , false) ∷ δ) l)) x))
  where
  left-in  = within n m p ((i , false) ∷ δ) l
  right-in = within n m p ((i , true) ∷ δ) r
  sides : (y : _ ⊎ _) → soundJ m δ i l r (either (place left-in) (place right-in) y) ≡ soundJ n δ i l r y
  sides (inl a) = cong inl (within-reads n m p _ l a)
  sides (inr b) = cong inr (within-reads n m p _ r b)

searched-ordered : (δ : Decisions) (t : Tree A) → Ordered (searched δ t)
searched-ordered δ t n m p = within n m p δ t , within-reads n m p δ t

-- `extend`, that it keeps the derivation, and its laws, from `Budgets`.
module More {A : Set} (δ : Decisions) (t : Tree A) where
  open Extension (searched δ t) (ordered→nested (searched δ t) (searched-ordered δ t)) public

------------------------------------------------------------------------
-- How much fuel is needed. `height` counts each choice on a path, also one that is
-- decided already. `need` follows such a choice, and counts nothing for it.

need  : Decisions → Tree A → Nat
needC : Maybe Bool → Decisions → ID → Tree A → Tree A → Nat
need δ (ret _)        = zero
need δ (choice i l r) = needC (decided i δ) δ i l r
need δ fail           = zero
needC (just false) δ i l r = need δ l
needC (just true)  δ i l r = need δ r
needC nothing      δ i l r = suc (max (need ((i , false) ∷ δ) l) (need ((i , true) ∷ δ) r))

private
  max-least : (m n k : Nat) → m ≤ k → n ≤ k → max m n ≤ k
  max-least zero    n       k       p q = q
  max-least (suc m) zero    k       p q = p
  max-least (suc m) (suc n) (suc k) p q = max-least m n k p q

  both-done : (p q : Status) → Exhausted p → Exhausted q → Exhausted (both p q)
  both-done exhausted exhausted _ _ = tt

enough  : (n : Nat) (δ : Decisions) (t : Tree A) → need δ t ≤ n → Exhausted (status (search n δ t))
enoughC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → needC d δ i l r ≤ n → Exhausted (status (searchC d n δ i l r))
enough n δ (ret _)        p = tt
enough n δ (choice i l r) p = enoughC (decided i δ) n δ i l r p
enough n δ fail           p = tt
enoughC (just false) n       δ i l r p = enough n δ l p
enoughC (just true)  n       δ i l r p = enough n δ r p
enoughC nothing      (suc n) δ i l r p =
  let a , b = max-≤ (need ((i , false) ∷ δ) l) _ n p in both-done (status (search n _ l)) _ (enough n _ l a) (enough n _ r b)

needed  : (n : Nat) (δ : Decisions) (t : Tree A) → Exhausted (status (search n δ t)) → need δ t ≤ n
neededC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → Exhausted (status (searchC d n δ i l r)) → needC d δ i l r ≤ n
needed n δ (ret _)        e = tt
needed n δ (choice i l r) e = neededC (decided i δ) n δ i l r e
needed n δ fail           e = tt
neededC (just false) n       δ i l r e = needed n δ l e
neededC (just true)  n       δ i l r e = needed n δ r e
neededC nothing      (suc n) δ i l r e =
  let a , b = both-exhausted (status (search n ((i , false) ∷ δ) l)) _ e in max-least (need ((i , false) ∷ δ) l) _ n (needed n _ l a) (needed n _ r b)

-- The bound of Kics.Runtime is enough whatever was decided before, and `need` is the least.
need≤height : (δ : Decisions) (t : Tree A) → need δ t ≤ height t
need≤height δ t = needed (height t) δ t (exhausts (height t) δ t (≤-refl (height t)))

------------------------------------------------------------------------
-- So exhaustion stays, and then the whole result does

persists : (δ : Decisions) (t : Tree A) → Persistent (searched δ t)
persists δ t n m p e = enough m δ t (≤-trans (need δ t) n m (needed n δ t e) p)

finishes : (δ : Decisions) (t : Tree A) → Finishes (searched δ t)
finishes δ t = height t , exhausts (height t) δ t (≤-refl (height t))

stable : (δ : Decisions) (t : Tree A) (n m : Nat) → n ≤ m → Exhausted (status (search n δ t)) → search n δ t ≡ search m δ t
stable δ t = same-result (searched δ t) (searched-ordered δ t) (persists δ t)

-- All budgets from the height on give the same ordered answers.
stable-from-height : (δ : Decisions) (t : Tree A) (n : Nat) → height t ≤ n → search n δ t ≡ search (height t) δ t
stable-from-height δ t n p = sym (stable δ t (height t) n p (snd (finishes δ t)))
