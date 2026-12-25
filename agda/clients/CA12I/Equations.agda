{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12I, what the descent returns, for every key and every trie: the empty key,
-- keys that begin or continue others, and tries with useless nodes are not excepted.
-- The two states ARE the tries that `put` makes, not only tries with equal lookups.
module CA12I.Equations where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ID; sameID)
open import Link.States using (sameID-refl)
open import CA10D.Trie
open import CA10D.Agreement using (newest; at-put)
open import CA10D.Store using (other-key)
open import CA12I.Descent

-- The three equations together, by the answer that came back. A miss promises an
-- update for EVERY value.
Reads : {V : Set} → List Bool → Trie V → Descent V → Set
Reads     i t (found v) = at t i ≡ just v
Reads {V} i t (open′ p) = (at t i ≡ nothing) × ((v : V) → fill p v ≡ put i v t)

private
  below0 : {V : Set} (i : List Bool) (m : Maybe V) (l r : Trie V) (d : Descent V)
         → Reads i l d → Reads (false ∷ i) (node m l r) (on0 m r d)
  below0 i m l r (found _) e       = e
  below0 i m l r (open′ _) (e , f) = e , λ v → cong (λ u → node m u r) (f v)

  below1 : {V : Set} (i : List Bool) (m : Maybe V) (l r : Trie V) (d : Descent V)
         → Reads i r d → Reads (true ∷ i) (node m l r) (on1 m l d)
  below1 i m l r (found _) e       = e
  below1 i m l r (open′ _) (e , f) = e , λ v → cong (node m l) (f v)

reads : {V : Set} (i : List Bool) (t : Trie V) → Reads i t (descend i t)
reads []          leaf                = refl , λ _ → refl
reads (_ ∷ _)     leaf                = refl , λ _ → refl
reads []          (node (just _) _ _) = refl
reads []          (node nothing _ _)  = refl , λ _ → refl
reads (false ∷ i) (node m l r)        = below0 i m l r (descend i l) (reads i l)
reads (true ∷ i)  (node m l r)        = below1 i m l r (descend i r) (reads i r)

-- The same said of an answer that is in hand.
answer : {V : Set} → Descent V → Maybe V
answer (found v) = just v
answer (open′ _) = nothing

same-lookup : {V : Set} (i : List Bool) (t : Trie V) → answer (descend i t) ≡ at t i
same-lookup i t = by (descend i t) (reads i t)
  where
  by : ∀ d → Reads i t d → answer d ≡ at t i
  by (found _) e       = sym e
  by (open′ _) (e , _) = sym e

same-update : {V : Set} (i : List Bool) (t : Trie V) {p : Path V} → descend i t ≡ open′ p → (v : V) → fill p v ≡ put i v t
same-update i t e = snd (subst (Reads i t) e (reads i t))

------------------------------------------------------------------------
-- The two states of one choice. Each differs from the parent at the key alone, and
-- says there what was put there, whatever was put into the other one.

module _ {V : Set} (i : ID) (t : Trie V) {p : Path V} (e : descend i t ≡ open′ p) where

  reads-as : (v : V) (j : ID) → at (fill p v) j ≡ newest (sameID j i) v (at t j)
  reads-as v j = trans (cong (λ u → at u j) (same-update i t e v)) (at-put i v t j)

  own-decision : (v : V) → at (fill p v) i ≡ just v
  own-decision v = trans (reads-as v i) (cong (λ b → newest b v (at t i)) (sameID-refl i))

  parent-elsewhere : (v : V) (j : ID) → (i ≡ j → ⊥) → at (fill p v) j ≡ at t j
  parent-elsewhere v j i≢j = trans (reads-as v j) (cong (λ b → newest b v (at t j)) (other-key i j i≢j))

  siblings-elsewhere : (v w : V) (j : ID) → (i ≡ j → ⊥) → at (fill p v) j ≡ at (fill p w) j
  siblings-elsewhere v w j i≢j = trans (parent-elsewhere v j i≢j) (sym (parent-elsewhere w j i≢j))

------------------------------------------------------------------------
-- The alternative returns the same two states, without the path

take-both : {V : Set} → V → V → Descent V → Twins V
take-both a b (found v) = found v
take-both a b (open′ p) = two (fill p a) (fill p b)

private
  both-0 : {V : Set} (a b : V) (m : Maybe V) (r : Trie V) (d : Descent V) → both0 m r (take-both a b d) ≡ take-both a b (on0 m r d)
  both-0 a b m r (found _) = refl
  both-0 a b m r (open′ _) = refl

  both-1 : {V : Set} (a b : V) (m : Maybe V) (l : Trie V) (d : Descent V) → both1 m l (take-both a b d) ≡ take-both a b (on1 m l d)
  both-1 a b m l (found _) = refl
  both-1 a b m l (open′ _) = refl

same-twins : {V : Set} (a b : V) (i : List Bool) (t : Trie V) → twins a b i t ≡ take-both a b (descend i t)
same-twins a b []          leaf                = refl
same-twins a b (_ ∷ _)     leaf                = refl
same-twins a b []          (node (just _) _ _) = refl
same-twins a b []          (node nothing _ _)  = refl
same-twins a b (false ∷ i) (node m l r)        = trans (cong (both0 m r) (same-twins a b i l)) (both-0 a b m r (descend i l))
same-twins a b (true ∷ i)  (node m l r)        = trans (cong (both1 m l) (same-twins a b i r)) (both-1 a b m l (descend i r))
