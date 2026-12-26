{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21F, the order condition of CA20C with fuel: each split that is PAID for takes the
-- first open key of the word. A split where the fuel is gone is not looked at, and neither
-- is anything below it. The condition is decided by one walk over the paid splits.
module CA21F.Paid where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; sameID ; decided ; search ; status ; Exhausted)
open import CA14C.Program using (Keys ; map)
open import CA18D.Word using (sameID-self ; sameID-sound)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends ; endsC ; step ; ends-status ; searched)
open import CA20C.Order using (first-open ; Ordered ; OrderedC)

private variable
  A : Set

Paid  : (m : Nat) → Keys m → Nat → Decisions → Tree A → Set
PaidC : Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Set
Paid m ws f δ (ret _)        = ⊤
Paid m ws f δ fail           = ⊤
Paid m ws f δ (choice i l r) = PaidC (decided i δ) m ws f δ i l r
PaidC (just false) m ws f       δ i l r = Paid m ws f δ l
PaidC (just true)  m ws f       δ i l r = Paid m ws f δ r
PaidC nothing      m ws zero    δ i l r = ⊤
PaidC nothing      m ws (suc f) δ i l r = (first-open m ws δ ≡ just i) × (Paid m ws f ((i , false) ∷ δ) l × Paid m ws f ((i , true) ∷ δ) r)

------------------------------------------------------------------------
-- The decision. The key comes first, so nothing below a wrong split is looked at.

private
  the : ID → Maybe ID → ID
  the j (just i) = i
  the j nothing  = j

is-key : (o : Maybe ID) (i : ID) → Dec (o ≡ just i)
is-key nothing  i = no λ ()
is-key (just j) i with sameID j i in q
... | true  = yes (cong just (sameID-sound j i q))
... | false = no λ e → apart (trans (sym (trans (cong (λ k → sameID k i) (cong (the j) e)) (sameID-self i))) q)
  where
  apart : true ≡ false → ⊥
  apart ()

paid?  : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Dec (Paid m ws f δ t)
paidC? : (c : Maybe Bool) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → Dec (PaidC c m ws f δ i l r)
paid? m ws f δ (ret _)        = yes tt
paid? m ws f δ fail           = yes tt
paid? m ws f δ (choice i l r) = paidC? (decided i δ) m ws f δ i l r
paidC? (just false) m ws f       δ i l r = paid? m ws f δ l
paidC? (just true)  m ws f       δ i l r = paid? m ws f δ r
paidC? nothing      m ws zero    δ i l r = yes tt
paidC? nothing      m ws (suc f) δ i l r with is-key (first-open m ws δ) i
... | no w  = no λ p → w (fst p)
... | yes o with paid? m ws f ((i , false) ∷ δ) l
...   | no w  = no λ p → w (fst (snd p))
...   | yes p with paid? m ws f ((i , true) ∷ δ) r
...     | no w  = no λ p → w (snd (snd p))
...     | yes q = yes (o , p , q)

------------------------------------------------------------------------
-- Less fuel asks for less. The condition for all fuels is CA20C's `Ordered`.

paid-less : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Paid m ws (suc f) δ t → Paid m ws f δ t
paid-less m ws f δ (ret _)        p = tt
paid-less m ws f δ fail           p = tt
paid-less m ws f δ (choice i l r) p = go (decided i δ) f p
  where
  go : (c : Maybe Bool) (f : Nat) → PaidC c m ws (suc f) δ i l r → PaidC c m ws f δ i l r
  go (just false) f       p           = paid-less m ws f δ l p
  go (just true)  f       p           = paid-less m ws f δ r p
  go nothing      zero    p           = tt
  go nothing      (suc f) (o , p , q) = o , paid-less m ws f _ l p , paid-less m ws f _ r q

ordered-paid : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Ordered m ws δ t → Paid m ws f δ t
ordered-paid m ws f δ (ret _)        o = tt
ordered-paid m ws f δ fail           o = tt
ordered-paid m ws f δ (choice i l r) o = go (decided i δ) f o
  where
  go : (c : Maybe Bool) (f : Nat) → OrderedC c m ws δ i l r → PaidC c m ws f δ i l r
  go (just false) f       o           = ordered-paid m ws f δ l o
  go (just true)  f       o           = ordered-paid m ws f δ r o
  go nothing      zero    o           = tt
  go nothing      (suc f) (o , p , q) = o , ordered-paid m ws f _ l p , ordered-paid m ws f _ r q

paid-ordered : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) → ((f : Nat) → Paid m ws f δ t) → Ordered m ws δ t
paid-ordered m ws δ (ret _)        h = tt
paid-ordered m ws δ fail           h = tt
paid-ordered m ws δ (choice i l r) h = go (decided i δ) h
  where
  go : (c : Maybe Bool) → ((f : Nat) → PaidC c m ws f δ i l r) → OrderedC c m ws δ i l r
  go (just false) h = paid-ordered m ws δ l h
  go (just true)  h = paid-ordered m ws δ r h
  go nothing      h = fst (h 1) , paid-ordered m ws _ l (λ f → fst (snd (h (suc f)))) , paid-ordered m ws _ r (λ f → snd (snd (h (suc f))))

-- One fuel is enough if the runtime's search is exhausted with it.
private
  no-halts : List (End A) → Set
  no-halts es = Exhausted (ends-status es)

  left-ends : (i : ID) (b : Bool) (es fs : List (End A)) → no-halts (map (step i b) es ++ fs) → no-halts es × no-halts fs
  left-ends i b []             fs x = tt , x
  left-ends i b ((r , won _) ∷ es)  fs x = left-ends i b es fs x
  left-ends i b ((r , lost) ∷ es)   fs x = left-ends i b es fs x
  left-ends i b ((r , halted) ∷ es) fs ()

  all-ends : (i : ID) (b : Bool) (es : List (End A)) → no-halts (map (step i b) es) → no-halts es
  all-ends i b []             x = tt
  all-ends i b ((r , won _) ∷ es)  x = all-ends i b es x
  all-ends i b ((r , lost) ∷ es)   x = all-ends i b es x
  all-ends i b ((r , halted) ∷ es) ()

  whole : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → no-halts (ends f δ t) → Paid m ws f δ t → Ordered m ws δ t
  whole m ws f δ (ret _)        x p = tt
  whole m ws f δ fail           x p = tt
  whole m ws f δ (choice i l r) x p = go (decided i δ) f x p
    where
    go : (c : Maybe Bool) (f : Nat) → no-halts (endsC c f δ i l r) → PaidC c m ws f δ i l r → OrderedC c m ws δ i l r
    go (just false) f       x p           = whole m ws f δ l x p
    go (just true)  f       x p           = whole m ws f δ r x p
    go nothing      zero    () p
    go nothing      (suc f) x (o , p , q) = let a , b = left-ends i false (ends f ((i , false) ∷ δ) l) _ x in
      o , whole m ws f _ l a p , whole m ws f _ r (all-ends i true (ends f ((i , true) ∷ δ) r) b) q

exhausted-ordered : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Exhausted (status (search f δ t)) → Paid m ws f δ t → Ordered m ws δ t
exhausted-ordered m ws f δ t x = whole m ws f δ t (subst (λ o → Exhausted (status o)) (searched f δ t) x)
