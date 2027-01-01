{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37L: links are not shared tuples. In a sound ledger two members that share a tuple are linked, so they are in one region. The other way round it fails: a link only says that
-- nobody knows better, and two members of one region may share nothing (Controls.agda). Only a link whose number is known to be exact stands for a tuple.

module CA37L.Shared where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; subst)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing)
open import CA29D.Forest using (Family ; at)
open import CA30R.Ledger using (Ledger ; look ; high)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA33D.Classes using (is-zero)
open import CA34H.Cliques using (apart)
open import CA34H.Right using (module Certain)
open import CA37L.Paths

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound)
  open Certain d Shows listed meet meet-exact number number-right using (apart-empty)

  module _ {n : Nat} (xs : Family X n) (t : Ledger n) where

    private
      shows-none : (x : X) → number x ≡ 0 → (v : A) → Shows x v → ⊥
      shows-none x e v p = none (fst (listed x)) (trans (number-right x (fst (listed x)) (snd (listed x))) e) (snd (snd (snd (listed x)) v) p)
        where
        none : (us : List A) → size us ≡ 0 → v ∈ us → ⊥
        none []      _  ()
        none (_ ∷ _) () _

    -- A tuple in both
    share-linked : Sound xs t → (a b : Var n) (v : A) → Shows (at xs a) v → Shows (at xs b) v → Link t a b
    share-linked s a b v p q = linked (not-apart a b p q) (not-apart b a q p)
      where
      not-apart : (a b : Var n) → Shows (at xs a) v → Shows (at xs b) v → apart t a b ≡ false
      not-apart a b p q = by (apart t a b) refl
        where
        by : (c : Bool) → apart t a b ≡ c → c ≡ false
        by false _ = refl
        by true  e = ⊥-elim (shows-none _ (apart-empty xs t s a b e) v (snd (meet-exact (at xs a) (at xs b) v) (p , q)))

    share-together : Sound xs t → (W : Both-ways t) (a b : Var n) (v : A) → Shows (at xs a) v → Shows (at xs b) v → Together t W a b
    share-together s W a b v p q = path-together t W (here over share-linked s a b v p q)

    -- If the number of the pair is exact, a link stands for a tuple in both.
    linked-share : (a b : Var n) → high (look t a b) ≡ number (meet (at xs a) (at xs b)) → Link t a b → Σ A λ v → Shows (at xs a) v × Shows (at xs b) v
    linked-share a b e (linked p _) = by (fst L) (trans (number-right both (fst L) (snd L)) (sym e)) λ v i → fst (snd (snd L) v) i
      where
      both = meet (at xs a) (at xs b)
      L = listed both
      by : (us : List A) → size us ≡ high (look t a b) → ((v : A) → v ∈ us → Shows both v) → Σ A λ v → Shows (at xs a) v × Shows (at xs b) v
      by []       z _ = ⊥-elim (never (trans (sym (no-number z)) p))
        where
        never : true ≡ false → ⊥
        never ()
        no-number : 0 ≡ high (look t a b) → is-zero (high (look t a b)) ≡ true
        no-number z = subst (λ h → is-zero h ≡ true) z refl
      by (v ∷ us) _ h = v , fst (meet-exact (at xs a) (at xs b) v) (h v (inl refl))
