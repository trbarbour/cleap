{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10B: what a position in the right-first list stands for, proved by
-- recursion on the tree. `search` and its theorems aren't used: this module takes
-- from the runtime only trees, decisions, outcomes and the meaning `Derivation`.
module CA10B.Reader where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (ID; Decisions; decided; Tree; ret; choice; fail; Derivation; DerivationC;
  Outcome; answers; status; Exhausted; both-exhausted; mapMaybe)
open import CA10B.Provider

swap⊎ : {A B : Set} → A ⊎ B ≅ B ⊎ A
swap⊎ = iso (λ { (inl a) → inr a ; (inr b) → inl b }) (λ { (inl b) → inr b ; (inr a) → inl a })
  (λ { (inl _) → refl ; (inr _) → refl }) (λ { (inl _) → refl ; (inr _) → refl })

------------------------------------------------------------------------
-- The reader: at every fuel, a position has a labelled derivation. The front of
-- the list is the right child, whose derivations are marked `inr`.

readᴿ  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
       → v ∈ answers (searchᴿ n δ t) → Derivation δ t v
readCᴿ : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
       → v ∈ answers (searchCᴿ m n δ i l r) → DerivationC m δ i l r v
readJᴿ : {A : Set} {v : A} (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
       → (v ∈ answers (searchᴿ n ((i , true) ∷ δ) r)) ⊎ (v ∈ answers (searchᴿ n ((i , false) ∷ δ) l))
       → DerivationC nothing δ i l r v
readᴿ n δ (ret w)        (inl p) = p
readᴿ n δ (choice i l r) m       = readCᴿ (decided i δ) n δ i l r m
readCᴿ (just false) n       δ i l r m = readᴿ n δ l m
readCᴿ (just true)  n       δ i l r m = readᴿ n δ r m
readCᴿ nothing      (suc n) δ i l r m = readJᴿ n δ i l r (∈-++⁻ (answers (searchᴿ n ((i , true) ∷ δ) r)) m)
readJᴿ n δ i l r (inl b) = inr (readᴿ n _ r b)
readJᴿ n δ i l r (inr a) = inl (readᴿ n _ l a)

------------------------------------------------------------------------
-- No two positions are read as one derivation, also after a cut: `findᴿ` gets the
-- position back.

findᴿ  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
       → Derivation δ t v → Maybe (v ∈ answers (searchᴿ n δ t))
findCᴿ : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
       → DerivationC m δ i l r v → Maybe (v ∈ answers (searchCᴿ m n δ i l r))
findᴿ n δ (ret w)        d = just (inl d)
findᴿ n δ (choice i l r) d = findCᴿ (decided i δ) n δ i l r d
findCᴿ (just false) n       δ i l r d       = findᴿ n δ l d
findCᴿ (just true)  n       δ i l r d       = findᴿ n δ r d
findCᴿ nothing      zero    δ i l r d       = nothing
findCᴿ nothing      (suc n) δ i l r (inl a) = mapMaybe (∈-++ʳ (answers (searchᴿ n ((i , true) ∷ δ) r))) (findᴿ n _ l a)
findCᴿ nothing      (suc n) δ i l r (inr b) = mapMaybe (∈-++ˡ (answers (searchᴿ n ((i , true) ∷ δ) r))) (findᴿ n _ r b)

find-readᴿ  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
            → (m : v ∈ answers (searchᴿ n δ t)) → findᴿ n δ t (readᴿ n δ t m) ≡ just m
find-readCᴿ : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
            → (p : v ∈ answers (searchCᴿ m n δ i l r)) → findCᴿ m n δ i l r (readCᴿ m n δ i l r p) ≡ just p
find-readJᴿ : {A : Set} {v : A} (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
            → (p : (v ∈ answers (searchᴿ n ((i , true) ∷ δ) r)) ⊎ (v ∈ answers (searchᴿ n ((i , false) ∷ δ) l)))
            → findCᴿ nothing (suc n) δ i l r (readJᴿ n δ i l r p)
            ≡ just (∈-++⁺ (answers (searchᴿ n ((i , true) ∷ δ) r)) p)
find-readᴿ n δ (ret w)        (inl p) = refl
find-readᴿ n δ (choice i l r) m       = find-readCᴿ (decided i δ) n δ i l r m
find-readCᴿ (just false) n       δ i l r p = find-readᴿ n δ l p
find-readCᴿ (just true)  n       δ i l r p = find-readᴿ n δ r p
find-readCᴿ nothing      (suc n) δ i l r p =
  trans (find-readJᴿ n δ i l r (∈-++⁻ xs p)) (cong just (from-to (∈-++ xs) p))
  where xs = answers (searchᴿ n ((i , true) ∷ δ) r)
find-readJᴿ n δ i l r (inl b) = cong (mapMaybe _) (find-readᴿ n _ r b)
find-readJᴿ n δ i l r (inr a) = cong (mapMaybe _) (find-readᴿ n _ l a)

just-injective : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-injective {a = a} e = cong (λ { nothing → a ; (just x) → x }) e

read-onceᴿ : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A) (m m′ : v ∈ answers (searchᴿ n δ t))
           → readᴿ n δ t m ≡ readᴿ n δ t m′ → m ≡ m′
read-onceᴿ n δ t m m′ e =
  just-injective (trans (sym (find-readᴿ n δ t m)) (trans (cong (findᴿ n δ t) e) (find-readᴿ n δ t m′)))

------------------------------------------------------------------------
-- An exhausted run has every derivation once, and its forward map is the reader

exactᴿ  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A)
        → Exhausted (status (searchᴿ n δ t)) → v ∈ answers (searchᴿ n δ t) ≅ Derivation δ t v
exactCᴿ : {A : Set} {v : A} (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
        → Exhausted (status (searchCᴿ m n δ i l r))
        → v ∈ answers (searchCᴿ m n δ i l r) ≅ DerivationC m δ i l r v
exactᴿ n δ (ret w)        e = ∈-one
exactᴿ n δ (choice i l r) e = exactCᴿ (decided i δ) n δ i l r e
exactᴿ n δ fail           e = id≅
exactCᴿ (just false) n       δ i l r e = exactᴿ n δ l e
exactCᴿ (just true)  n       δ i l r e = exactᴿ n δ r e
exactCᴿ nothing      (suc n) δ i l r e =
  ∈-++ (answers (searchᴿ n ((i , true) ∷ δ) r)) ∘≅ (exactᴿ n _ r (fst ends) ⊎≅ exactᴿ n _ l (snd ends)) ∘≅ swap⊎
  where ends = both-exhausted (status (searchᴿ n ((i , true) ∷ δ) r))
                              (status (searchᴿ n ((i , false) ∷ δ) l)) e

exact-readᴿ  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A) (x : Exhausted (status (searchᴿ n δ t)))
             → (m : v ∈ answers (searchᴿ n δ t)) → to (exactᴿ n δ t x) m ≡ readᴿ n δ t m
exact-readCᴿ : {A : Set} {v : A} (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
             → (x : Exhausted (status (searchCᴿ d n δ i l r)))
             → (m : v ∈ answers (searchCᴿ d n δ i l r)) → to (exactCᴿ d n δ i l r x) m ≡ readCᴿ d n δ i l r m
exact-readᴿ n δ (ret w)        x (inl p) = refl
exact-readᴿ n δ (choice i l r) x m = exact-readCᴿ (decided i δ) n δ i l r x m
exact-readCᴿ (just false) n       δ i l r x m = exact-readᴿ n δ l x m
exact-readCᴿ (just true)  n       δ i l r x m = exact-readᴿ n δ r x m
exact-readCᴿ nothing      (suc n) δ i l r x m with ∈-++⁻ (answers (searchᴿ n ((i , true) ∷ δ) r)) m
... | inl b = cong inr (exact-readᴿ n _ r _ b)
... | inr a = cong inl (exact-readᴿ n _ l _ a)
