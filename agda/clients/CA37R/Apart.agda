{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, the regions of a sound ledger add up: the number of the union is the sum of the numbers of the regions' unions (`adds-up`). CA36D
-- proves that the sums of its own limits are safe. Here the numbers themselves are needed, since each region gets limits by another way.
module CA37R.Apart where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (+-zero)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing ; either-and-both ; united)
open import CA29D.Exact using (empty-size) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA34H.Right using (module Certain)
open import CA36D.Regions using (regions ; as-family)
open import CA36D.Split using (Separate ; Across ; separate ; its-region)

module Add {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
           (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
           (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some ; some-at ; union)
  open Certain d Shows listed meet meet-exact number number-right using (apart-empty)

  module _ {n : Nat} (xs : Family X n) where

    members : (g : List (Var n)) → Family X (size g)
    members g = each (at xs) (as-family g)

    -- How many tuples the members of a region show together
    number-in : List (Var n) → Nat
    number-in g = size (fst (union (members g)))

    sum-in : List (List (Var n)) → Nat
    sum-in []       = 0
    sum-in (g ∷ gs) = number-in g + sum-in gs

    private
      -- Shown by a member of this list, or of one of these lists
      By : List (Var n) → A → Set
      By g v = Σ (Var n) λ i → (i ∈ g) × Shows (at xs i) v

      By-any : List (List (Var n)) → A → Set
      By-any []       v = ⊥
      By-any (g ∷ gs) v = Some (members g) v ⊎ By-any gs v

      in-members : (g : List (Var n)) (v : A) → Some (members g) v ⇔ By g v
      in-members []      v = (λ ()) , λ { (_ , () , _) }
      in-members (m ∷ g) v = (λ { (inl p) → let i , j , q = fst (in-members g v) p in i , inr j , q ; (inr q) → m , inl refl , q })
                           , λ { (i , inl e , q) → inr (subst (λ i → Shows (at xs i) v) (sym e) q) ; (i , inr j , q) → inl (snd (in-members g v) (i , j , q)) }

      by-one : (gs : List (List (Var n))) (v : A) → By-any gs v → Σ (List (Var n)) λ g → (g ∈ gs) × By g v
      by-one (g ∷ gs) v (inl p) = g , inl refl , fst (in-members g v) p
      by-one (g ∷ gs) v (inr p) = let h , i , q = by-one gs v p in h , inr i , q

      one-by : (gs : List (List (Var n))) (v : A) (g : List (Var n)) → g ∈ gs → By g v → By-any gs v
      one-by (h ∷ gs) v g (inl e) p = inl (snd (in-members h v) (subst (λ h → By h v) (sym e) p))
      one-by (h ∷ gs) v g (inr i) p = inr (one-by gs v g i p)

      all-of-them : (gs : List (List (Var n))) → Σ (List A) (Listing d (By-any gs))
      all-of-them []       = [] , (λ a ()) , λ a → (λ ()) , λ ()
      all-of-them (g ∷ gs) = united d (fst (union (members g))) (fst (all-of-them gs)) (snd (union (members g))) (snd (all-of-them gs))

    module _ (t : Ledger n) (s : Sound xs t) where
      private
        shows-none : (x : X) → number x ≡ 0 → (v : A) → Shows x v → ⊥
        shows-none x e v p = none (fst (listed x)) (trans (number-right x (fst (listed x)) (snd (listed x))) e) (snd (snd (snd (listed x)) v) p)
          where
          none : (us : List A) → size us ≡ 0 → v ∈ us → ⊥
          none []      _  ()
          none (_ ∷ _) () _

        not-both : (a b : Var n) → Across t a b → (v : A) → Shows (at xs a) v → Shows (at xs b) v → ⊥
        not-both a b (inl e) v p q = shows-none _ (apart-empty xs t s a b e) v (snd (meet-exact (at xs a) (at xs b) v) (p , q))
        not-both a b (inr e) v p q = shows-none _ (apart-empty xs t s b a e) v (snd (meet-exact (at xs b) (at xs a) v) (q , p))

        separate-sum : (gs : List (List (Var n))) → Separate t gs → (us : List A) → Listing d (By-any gs) us → size us ≡ sum-in gs
        separate-sum []       _       us U = empty-size d us λ a m → fst (snd U a) m
        separate-sum (g ∷ gs) (c , S) us U = trans (sym (+-zero (size us))) (trans (either-and-both d (fst G) (fst R) us [] (snd G) (snd R) U ((λ a ()) , nowhere))
            (cong (size (fst G) +_) (separate-sum gs S (fst R) (snd R))))
          where
          G = union (members g)
          R = all-of-them gs
          nowhere : (v : A) → v ∈ [] ⇔ (Some (members g) v × By-any gs v)
          nowhere v = (λ ()) , λ (p , q) →
            let i , j , u = fst (in-members g v) p
                h , k , i′ , j′ , u′ = by-one gs v q
            in ⊥-elim (not-both i i′ (c h k i i′ j j′) v u u′)

      adds-up : (us : List A) → Listing d (Some xs) us → size us ≡ sum-in (regions t)
      adds-up us (o , h) = separate-sum (regions t) (separate t) us (o , λ v → (λ m → there v (fst (h v) m)) , λ p → snd (h v) (back v p))
        where
        there : (v : A) → Some xs v → By-any (regions t) v
        there v p = let i , q = fst (some-at xs v) p
                        g , j , k = its-region t i
                    in one-by (regions t) v g j (i , k , q)
        back : (v : A) → By-any (regions t) v → Some xs v
        back v p = let g , _ , i , _ , q = by-one (regions t) v p in snd (some-at xs v) (i , q)
