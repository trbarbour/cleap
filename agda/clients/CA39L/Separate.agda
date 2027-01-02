{-# OPTIONS --safe --cubical-compatible #-}

-- Local copy of the private separation argument in CA36D.Split.
-- We need it on each suffix while grow is still ordering the members.
module CA39L.Separate where
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose ; +-assoc ; +-comm)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone ; same)
open import CA30R.Ledger using (Ledger)
open import CA34H.Cliques using (apart ; names)
open import CA36D.Regions

import CA36D.Split as S
private variable
  A : Set
  n : Nat

private
  either : (ms : List A) {ks : List A} {a : A} → a ∈ (ms ++ ks) → (a ∈ ms) ⊎ (a ∈ ks)
  either []       i       = inr i
  either (m ∷ ms) (inl e) = inl (inl e)
  either (m ∷ ms) (inr i) = by (either ms i)
    where
    by : _ → _
    by (inl j) = inl (inr j)
    by (inr j) = inr j

  both-yes : (a b : Bool) → choose a b false ≡ true → (a ≡ true) × (b ≡ true)
  both-yes true  b e = refl , e
  both-yes false b ()

module _ (t : Ledger n) where
  private
    Across = S.Across t
    Beyond = S.Beyond t
    Separate = S.Separate t
    turned : {a b : Var n} → Across a b → Across b a
    turned (inl e) = inr e
    turned (inr e) = inl e

    from-each : (i : Var n) (g : List (Var n)) → from-all t i g ≡ true → (a : Var n) → a ∈ g → apart t a i ≡ true
    from-each i []       e a ()
    from-each i (m ∷ ms) e a (inl p) = subst (λ m → apart t m i ≡ true) p (fst (both-yes (apart t m i) (from-all t i ms) e))
    from-each i (m ∷ ms) e a (inr j) = from-each i ms (snd (both-yes (apart t m i) (from-all t i ms) e)) a j

    -- The region of i has only i and members of the regions before, and the others were there before.
    From : Var n → List (List (Var n)) → Grown n → Set
    From i gs (grown h hs) = ((a : Var n) → a ∈ h → (a ≡ i) ⊎ Σ (List (Var n)) λ g → (g ∈ gs) × (a ∈ g)) × ((k : List (Var n)) → k ∈ hs → k ∈ gs)

    beside-from : (i : Var n) (g : List (Var n)) (gs : List (List (Var n))) (b : Bool) (r : Grown n) → From i gs r → From i (g ∷ gs) (beside g b r)
    beside-from i g gs b (grown h hs) (own , old) = by b
      where
      further : (a : Var n) → a ∈ h → (a ≡ i) ⊎ Σ (List (Var n)) λ k → (k ∈ (g ∷ gs)) × (a ∈ k)
      further a j = on (own a j)
        where
        on : _ → _
        on (inl e)           = inl e
        on (inr (k , l , m)) = inr (k , inr l , m)
      by : (b : Bool) → From i (g ∷ gs) (beside g b (grown h hs))
      by true  = further , λ { k (inl e) → inl e ; k (inr l) → inr (old k l) }
      by false = (λ a j → on a (either h j)) , λ k l → inr (old k l)
        where
        on : (a : Var n) → (a ∈ h) ⊎ (a ∈ g) → _
        on a (inl j) = further a j
        on a (inr j) = inr (g , inl refl , j)

    grow-from : (i : Var n) (gs : List (List (Var n))) → From i gs (grow t i gs)
    grow-from i []       = (λ { a (inl e) → inl (sym e) ; a (inr ()) }) , λ { k () }
    grow-from i (g ∷ gs) = beside-from i g gs (from-all t i g) (grow t i gs) (grow-from i gs)

    grow-separate : (i : Var n) (gs : List (List (Var n))) → Separate gs → Separate (with-own (grow t i gs))
    grow-separate i []       _       = (λ { h () }) , tt
    grow-separate i (g ∷ gs) (s , S) = by (from-all t i g) refl (grow t i gs) (grow-from i gs) (grow-separate i gs S)
      where
      by : (b : Bool) → from-all t i g ≡ b → (r : Grown n) → From i gs r → Separate (with-own r) → Separate (with-own (beside g b r))
      by true  e (grown h hs) (own , old) (u , U) = (λ { k (inl p) → subst (Beyond h) p to-g ; k (inr j) → u k j }) , (λ k j → s k (old k j)) , U
        where
        to-g : Beyond h g
        to-g a b j l = on (own a j)
          where
          on : _ → Across a b
          on (inl p)           = inr (subst (λ a → apart t b a ≡ true) (sym p) (from-each i g e b l))
          on (inr (k , m , o)) = turned (s k m b a l o)
      by false _ (grown h hs) (own , old) (u , U) = (λ k j a b l m → on k j a b m (either h l)) , U
        where
        on : (k : List (Var n)) → k ∈ hs → (a b : Var n) → b ∈ k → (a ∈ h) ⊎ (a ∈ g) → Across a b
        on k j a b m (inl l) = u k j a b l m
        on k j a b m (inr l) = s k (old k j) a b l m

  all-separate : (ms : List (Var n)) → Separate (regions-of t ms)
  all-separate []       = tt
  all-separate (i ∷ ms) = grow-separate i (regions-of t ms) (all-separate ms)
