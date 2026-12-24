{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12B: every path that a search can follow to an end, also one that ends in
-- failure. A derivation is such a path that ends in a value. `Derivation` of
-- Kics.Runtime has nothing for the others, so prices alone can't speak of them.
module CA12B.Paths where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA11E.Price using (price; priceC)

private variable
  A : Set
  v : A

data End (A : Set) : Set where
  returned : A → End A
  failed   : End A

------------------------------------------------------------------------
-- The paths of `t` that agree with the decisions `δ` made before. A choice that is
-- decided has one way on, and the other side has no path at all.

Terminal  : Decisions → Tree A → Set
TerminalC : Maybe Bool → Decisions → ID → Tree A → Tree A → Set
Terminal δ (ret _)        = ⊤
Terminal δ (choice i l r) = TerminalC (decided i δ) δ i l r
Terminal δ fail           = ⊤
TerminalC (just false) δ i l r = Terminal δ l
TerminalC (just true)  δ i l r = Terminal δ r
TerminalC nothing      δ i l r = Terminal ((i , false) ∷ δ) l ⊎ Terminal ((i , true) ∷ δ) r

end  : (δ : Decisions) (t : Tree A) → Terminal δ t → End A
endC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → TerminalC d δ i l r → End A
end δ (ret w)        p = returned w
end δ (choice i l r) p = endC (decided i δ) δ i l r p
end δ fail           p = failed
endC (just false) δ i l r p       = end δ l p
endC (just true)  δ i l r p       = end δ r p
endC nothing      δ i l r (inl p) = end _ l p
endC nothing      δ i l r (inr p) = end _ r p

-- The choices that were open when the path met them.
fresh  : (δ : Decisions) (t : Tree A) → Terminal δ t → Nat
freshC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → TerminalC d δ i l r → Nat
fresh δ (ret _)        p = zero
fresh δ (choice i l r) p = freshC (decided i δ) δ i l r p
fresh δ fail           p = zero
freshC (just false) δ i l r p       = fresh δ l p
freshC (just true)  δ i l r p       = fresh δ r p
freshC nothing      δ i l r (inl p) = suc (fresh _ l p)
freshC nothing      δ i l r (inr p) = suc (fresh _ r p)

-- What was decided at them, the last one first, as in `Decisions`. This is how a
-- witness is shown to a reader. The path ends with these in front of `δ`.
asked  : (δ : Decisions) (t : Tree A) → Terminal δ t → Decisions
askedC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → TerminalC d δ i l r → Decisions
asked δ (ret _)        p = []
asked δ (choice i l r) p = askedC (decided i δ) δ i l r p
asked δ fail           p = []
askedC (just false) δ i l r p       = asked δ l p
askedC (just true)  δ i l r p       = asked δ r p
askedC nothing      δ i l r (inl p) = asked _ l p ++ (i , false) ∷ []
askedC nothing      δ i l r (inr p) = asked _ r p ++ (i , true) ∷ []

length : List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

private
  length-snoc : (xs : List A) (x : A) → length (xs ++ x ∷ []) ≡ suc (length xs)
  length-snoc []       x = refl
  length-snoc (_ ∷ xs) x = cong suc (length-snoc xs x)

fresh-asked  : (δ : Decisions) (t : Tree A) (p : Terminal δ t) → length (asked δ t p) ≡ fresh δ t p
fresh-askedC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (p : TerminalC d δ i l r)
             → length (askedC d δ i l r p) ≡ freshC d δ i l r p
fresh-asked δ (ret _)        p = refl
fresh-asked δ (choice i l r) p = fresh-askedC (decided i δ) δ i l r p
fresh-asked δ fail           p = refl
fresh-askedC (just false) δ i l r p       = fresh-asked δ l p
fresh-askedC (just true)  δ i l r p       = fresh-asked δ r p
fresh-askedC nothing      δ i l r (inl p) = trans (length-snoc (asked _ l p) _) (cong suc (fresh-asked _ l p))
fresh-askedC nothing      δ i l r (inr p) = trans (length-snoc (asked _ r p) _) (cong suc (fresh-asked _ r p))

------------------------------------------------------------------------
-- Successful paths and derivations

Returns : A → End A → Set
Returns v (returned w) = w ≡ v
Returns v failed       = ⊥

Fails : End A → Set
Fails (returned _) = ⊥
Fails failed       = ⊤

Success : (δ : Decisions) (t : Tree A) → A → Set
Success δ t v = Σ (Terminal δ t) λ p → Returns v (end δ t p)

SuccessC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → A → Set
SuccessC d δ i l r v = Σ (TerminalC d δ i l r) λ p → Returns v (endC d δ i l r p)

path  : (δ : Decisions) (t : Tree A) → Derivation δ t v → Success δ t v
pathC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → DerivationC d δ i l r v → SuccessC d δ i l r v
path δ (ret _)        d = tt , d
path δ (choice i l r) d = pathC (decided i δ) δ i l r d
pathC (just false) δ i l r d       = path δ l d
pathC (just true)  δ i l r d       = path δ r d
pathC nothing      δ i l r (inl d) = let p , e = path _ l d in inl p , e
pathC nothing      δ i l r (inr d) = let p , e = path _ r d in inr p , e

derived  : (δ : Decisions) (t : Tree A) (p : Terminal δ t) → Returns v (end δ t p) → Derivation δ t v
derivedC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (p : TerminalC d δ i l r)
         → Returns v (endC d δ i l r p) → DerivationC d δ i l r v
derived δ (ret _)        p e = e
derived δ (choice i l r) p e = derivedC (decided i δ) δ i l r p e
derivedC (just false) δ i l r p       e = derived δ l p e
derivedC (just true)  δ i l r p       e = derived δ r p e
derivedC nothing      δ i l r (inl p) e = inl (derived _ l p e)
derivedC nothing      δ i l r (inr p) e = inr (derived _ r p e)

derived-path  : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → derived δ t (fst (path δ t d)) (snd (path δ t d)) ≡ d
derived-pathC : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC c δ i l r v)
              → derivedC c δ i l r (fst (pathC c δ i l r d)) (snd (pathC c δ i l r d)) ≡ d
derived-path δ (ret _)        d = refl
derived-path δ (choice i l r) d = derived-pathC (decided i δ) δ i l r d
derived-pathC (just false) δ i l r d       = derived-path δ l d
derived-pathC (just true)  δ i l r d       = derived-path δ r d
derived-pathC nothing      δ i l r (inl d) = cong inl (derived-path _ l d)
derived-pathC nothing      δ i l r (inr d) = cong inr (derived-path _ r d)

path-derived  : (δ : Decisions) (t : Tree A) (p : Terminal δ t) (e : Returns v (end δ t p)) → path δ t (derived δ t p e) ≡ (p , e)
path-derivedC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (p : TerminalC d δ i l r) (e : Returns v (endC d δ i l r p))
              → pathC d δ i l r (derivedC d δ i l r p e) ≡ (p , e)
path-derived δ (ret _)        p e = refl
path-derived δ (choice i l r) p e = path-derivedC (decided i δ) δ i l r p e
path-derivedC (just false) δ i l r p       e = path-derived δ l p e
path-derivedC (just true)  δ i l r p       e = path-derived δ r p e
path-derivedC nothing      δ i l r (inl p) e = cong (λ { (p , e) → inl p , e }) (path-derived _ l p e)
path-derivedC nothing      δ i l r (inr p) e = cong (λ { (p , e) → inr p , e }) (path-derived _ r p e)

successes : (δ : Decisions) (t : Tree A) → Derivation δ t v ≅ Success δ t v
successes δ t = iso (path δ t) (λ { (p , e) → derived δ t p e }) (derived-path δ t) (λ { (p , e) → path-derived δ t p e })

-- CA11E's price is the number of open choices on that path.
fresh-price  : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → fresh δ t (fst (path δ t d)) ≡ price δ t d
fresh-priceC : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC c δ i l r v)
             → freshC c δ i l r (fst (pathC c δ i l r d)) ≡ priceC c δ i l r d
fresh-price δ (ret _)        d = refl
fresh-price δ (choice i l r) d = fresh-priceC (decided i δ) δ i l r d
fresh-priceC (just false) δ i l r d       = fresh-price δ l d
fresh-priceC (just true)  δ i l r d       = fresh-price δ r d
fresh-priceC nothing      δ i l r (inl d) = cong suc (fresh-price _ l d)
fresh-priceC nothing      δ i l r (inr d) = cong suc (fresh-price _ r d)

price-fresh : (δ : Decisions) (t : Tree A) (p : Terminal δ t) (e : Returns v (end δ t p)) → price δ t (derived δ t p e) ≡ fresh δ t p
price-fresh δ t p e = trans (sym (fresh-price δ t (derived δ t p e))) (cong (λ s → fresh δ t (fst s)) (path-derived δ t p e))
