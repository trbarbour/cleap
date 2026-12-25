{-# OPTIONS --safe --cubical-compatible #-}

-- The room that a recursive call leaves to its step. Going down from a place `s` by a
-- list of turns leads to the supply of the call. All identities below `s` that aren't
-- below that supply are `beside` it: the one at each place where a turn is taken, and
-- all of the side not taken. This region follows from the turns alone, and it is the
-- largest one that Link.Places.rec⁺ can accept for the step (`only-beside`).
module CA13E.Beside where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Supply; ID; left; right; ident)
open import Kics.Supplies using (own; own-left; own-right; below-left; below-right; siblings)
open import Link.Translate using (Region; nowhere; at; below; _∪_; _∋_; _⊆_; Apart)

-- The turns from a place, in the order in which they are taken.
data Turn : Set where
  L R : Turn

Turns : Set
Turns = List Turn

-- The place that they lead to.
follow : Turns → Supply → Supply
follow []      s = s
follow (L ∷ t) s = follow t (left s)
follow (R ∷ t) s = follow t (right s)

beside : Turns → Supply → Region
beside []      s = nowhere
beside (L ∷ t) s = at (ident s) ∪ below (right s) ∪ beside t (left s)
beside (R ∷ t) s = at (ident s) ∪ below (left s) ∪ beside t (right s)

------------------------------------------------------------------------
-- The order of the bits. A supply has its last turn in front. So the bits that the
-- turns put in front of `s` are the turns backwards: `L ∷ R ∷ []` gives
-- `true ∷ false ∷ s`, which is `right (left s)`.

path : Turns → List Bool
path t = follow t []

private
  ++-assoc : (p q s : List Bool) → ((p ++ q) ++ s) ≡ (p ++ (q ++ s))
  ++-assoc []      q s = refl
  ++-assoc (b ∷ p) q s = cong (b ∷_) (++-assoc p q s)

follow-++ : (t : Turns) (q s : Supply) → follow t (q ++ s) ≡ (follow t q ++ s)
follow-++ []      q s = refl
follow-++ (L ∷ t) q s = follow-++ t (left q) s
follow-++ (R ∷ t) q s = follow-++ t (right q) s

-- The same bits at every place, always in front of what is there.
follow-path : (t : Turns) (s : Supply) → follow t s ≡ (path t ++ s)
follow-path t s = follow-++ t [] s

-- First `t` and then `u`: the turns are appended in that order, and the paths in the other one.
follow-then : (t u : Turns) (s : Supply) → follow (t ++ u) s ≡ follow u (follow t s)
follow-then []      u s = refl
follow-then (L ∷ t) u s = follow-then t u (left s)
follow-then (R ∷ t) u s = follow-then t u (right s)

path-then : (t u : Turns) → path (t ++ u) ≡ (path u ++ path t)
path-then t u = trans (follow-then t u []) (follow-path u (path t))

------------------------------------------------------------------------
-- What rec⁺ asks for, at every place

follow-in : (t : Turns) (s : Supply) → below (follow t s) ⊆ below s
follow-in []      s i b = b
follow-in (L ∷ t) s i b = below-left s (follow-in t (left s) i b)
follow-in (R ∷ t) s i b = below-right s (follow-in t (right s) i b)

beside-in : (t : Turns) (s : Supply) → beside t s ⊆ below s
beside-in []      s i ()
beside-in (L ∷ t) s i (inl refl)    = own s
beside-in (L ∷ t) s i (inr (inl b)) = below-right s b
beside-in (L ∷ t) s i (inr (inr b)) = below-left s (beside-in t (left s) i b)
beside-in (R ∷ t) s i (inl refl)    = own s
beside-in (R ∷ t) s i (inr (inl b)) = below-left s b
beside-in (R ∷ t) s i (inr (inr b)) = below-right s (beside-in t (right s) i b)

fresh : (t : Turns) (s : Supply) → Apart (below (follow t s)) (beside t s)
fresh []      s i a ()
fresh (L ∷ t) s i a (inl refl)    = own-left s (follow-in t (left s) i a)
fresh (L ∷ t) s i a (inr (inl b)) = siblings s (follow-in t (left s) i a) b
fresh (L ∷ t) s i a (inr (inr b)) = fresh t (left s) i a b
fresh (R ∷ t) s i a (inl refl)    = own-right s (follow-in t (right s) i a)
fresh (R ∷ t) s i a (inr (inl b)) = siblings s b (follow-in t (right s) i a)
fresh (R ∷ t) s i a (inr (inr b)) = fresh t (right s) i a b

fresh-path : (t : Turns) (s : Supply) → Apart (below (path t ++ s)) (beside t s)
fresh-path t s = subst (λ p → Apart (below p) (beside t s)) (follow-path t s) (fresh t s)

------------------------------------------------------------------------
-- Nothing more could be allowed

private
  -- An identity below `s` is the one at `s`, or on one of the two sides.
  side : (s : Supply) (p : List Bool) → at s ∪ below (left s) ∪ below (right s) ∋ (p ++ s)
  side s [] = inl refl
  side s (b ∷ p) with side s p
  side s (false ∷ p) | inl e           = inr (inl ([] , cong (false ∷_) e))
  side s (true  ∷ p) | inl e           = inr (inr ([] , cong (true ∷_) e))
  side s (b ∷ p)     | inr (inl (q , e)) = inr (inl (b ∷ q , cong (b ∷_) e))
  side s (b ∷ p)     | inr (inr (q , e)) = inr (inr (b ∷ q , cong (b ∷_) e))

  sided : (s : Supply) → below s ⊆ at s ∪ below (left s) ∪ below (right s)
  sided s i (p , e) = subst (at s ∪ below (left s) ∪ below (right s) ∋_) (sym e) (side s p)

-- Every identity below `s` belongs to the call or is beside it, and by `fresh` not both.
split : (t : Turns) (s : Supply) → below s ⊆ below (follow t s) ∪ beside t s
split []      s i b = inl b
split (L ∷ t) s i b with sided s i b
... | inl e       = inr (inl e)
... | inr (inr r) = inr (inr (inl r))
... | inr (inl l) with split t (left s) i l
...   | inl c = inl c
...   | inr d = inr (inr (inr d))
split (R ∷ t) s i b with sided s i b
... | inl e       = inr (inl e)
... | inr (inl l) = inr (inr (inl l))
... | inr (inr r) with split t (right s) i r
...   | inl c = inl c
...   | inr d = inr (inr (inr d))

-- So a region meets the two premises of rec⁺ on a step exactly if it is beside the call.
only-beside : (t : Turns) (s : Supply) {A : Region} → A ⊆ below s → Apart (below (path t ++ s)) A → A ⊆ beside t s
only-beside t s inside apart i a with split t s i (inside i a)
... | inl c = ⊥-elim (apart i (subst (λ p → below p ∋ i) (follow-path t s) c) a)
... | inr b = b

beside-enough : (t : Turns) (s : Supply) {A : Region} → A ⊆ beside t s → (A ⊆ below s) × Apart (below (path t ++ s)) A
beside-enough t s a = (λ i x → beside-in t s i (a i x)) , λ i c x → fresh-path t s i c (a i x)
