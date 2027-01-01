{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38F, the smallest case in which a positive excess is less than what the five share. It can't be made of blocks (`CA38F.Exact`), so here a
-- member is any set of three things, and the theorem is CA37F's own.
--
-- The anchor has all three things. One further member has all three too, and the other two have the same two things. They share 3 + 2 + 2 = 7 with
-- the anchor, and twice the anchor is 6. So the excess is 1, and two things are in all.
module CA38F.Strict where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; cong ; subst ; unique)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (Once ; size ; size-same ; inl≢inr ; inr-same)
open import CA28P.Lists using (Listing)
open import CA30E.Fewest using (var-discrete)
open import CA37F.Anchor using (all-but-one)
import CA37F.Right as Anchored
import CA38F.Right as Right

-- A set of things, one bit for each
Members : Nat → Set
Members zero    = ⊤
Members (suc n) = Members n × Bool

private variable
  n : Nat

On : Bool → Set
On true  = ⊤
On false = ⊥

Has : Members n → Var n → Set
Has {suc n} (S , b) (inl _) = On b
Has {suc n} (S , b) (inr a) = Has S a

at-once : Bool → Bool → Bool
at-once true  b = b
at-once false b = false

both : Members n → Members n → Members n
both {zero}  _       _       = tt
both {suc n} (S , c) (T , b) = both S T , at-once c b

private
  older : List (Var n) → List (Var (suc n))
  older []       = []
  older (a ∷ as) = inr a ∷ older as

  newest : Bool → List (Var (suc n)) → List (Var (suc n))
  newest true  as = inl tt ∷ as
  newest false as = as

things : Members n → List (Var n)
things {zero}  _       = []
things {suc n} (S , b) = newest b (older (things S))

how-many : Members n → Nat
how-many S = size (things S)

both-has : (S T : Members n) (a : Var n) → Has (both S T) a ⇔ (Has S a × Has T a)
both-has {suc n} (S , true)  (T , b) (inl _) = (λ h → tt , h) , snd
both-has {suc n} (S , false) (T , b) (inl _) = (λ ()) , fst
both-has {suc n} (S , _)     (T , b) (inr a) = both-has S T a

private
  older-in : (as : List (Var n)) (a : Var n) → inr a ∈ older as → a ∈ as
  older-in (b ∷ as) a (inl e) = inl (inr-same e)
  older-in (b ∷ as) a (inr m) = inr (older-in as a m)

  in-older : (as : List (Var n)) (a : Var n) → a ∈ as → inr a ∈ older as
  in-older (b ∷ as) a (inl e) = inl (cong inr e)
  in-older (b ∷ as) a (inr m) = inr (in-older as a m)

  not-older : (as : List (Var n)) (x : ⊤) → inl x ∈ older as → ⊥
  not-older (b ∷ as) x (inl e) = inl≢inr (sym e)
  not-older (b ∷ as) x (inr m) = not-older as x m

  listed-in : (S : Members n) (a : Var n) → a ∈ things S ⇔ Has S a
  listed-in {suc n} (S , true)  (inl _) = (λ _ → tt) , λ _ → inl refl
  listed-in {suc n} (S , false) (inl x) = (λ m → not-older (things S) x m) , λ ()
  listed-in {suc n} (S , true)  (inr a) = (λ { (inl e) → ⊥-elim (inl≢inr e) ; (inr m) → fst (listed-in S a) (older-in (things S) a m) }) , λ h → inr (in-older (things S) a (snd (listed-in S a) h))
  listed-in {suc n} (S , false) (inr a) = (λ m → fst (listed-in S a) (older-in (things S) a m)) , λ h → in-older (things S) a (snd (listed-in S a) h)

  Different : List (Var n) → Set
  Different []       = ⊤
  Different (a ∷ as) = (a ∈ as → ⊥) × Different as

  older-differ : (as : List (Var n)) → Different as → Different (older as)
  older-differ []       _        = tt
  older-differ (a ∷ as) (d , ds) = (λ m → d (older-in as a m)) , older-differ as ds

  all-differ : (S : Members n) → Different (things S)
  all-differ {zero}  _           = tt
  all-differ {suc n} (S , true)  = not-older (things S) tt , older-differ (things S) (all-differ S)
  all-differ {suc n} (S , false) = older-differ (things S) (all-differ S)

  once : (as : List (Var n)) → Different as → Once as
  once         (b ∷ as) (d , ds) a (inl p) (inl q) = cong inl (unique (var-discrete _) p q)
  once         (b ∷ as) (d , ds) a (inl p) (inr m) = ⊥-elim (d (subst (_∈ as) (sym p) m))
  once         (b ∷ as) (d , ds) a (inr m) (inl q) = ⊥-elim (d (subst (_∈ as) (sym q) m))
  once         (b ∷ as) (d , ds) a (inr l) (inr m) = cong inr (once as ds a l m)

listing : (S : Members n) → Listing (var-discrete n) (Has S) (things S)
listing S = once (things S) (all-differ S) , listed-in S

module Sets {n : Nat} where
  counted : (S : Members n) (as : List (Var n)) → Listing (var-discrete n) (Has S) as → size as ≡ how-many S
  counted S as (o , h) = size-same as (things S) o (once (things S) (all-differ S)) (λ a m → snd (listed-in S a) (fst (h a) m)) (λ a m → snd (h a) (fst (listed-in S a) m))

  open Anchored.General (var-discrete n) Has (λ S → things S , listing S) both both-has how-many counted public using (with-all ; all-met ; anchor)
  open Right.General (var-discrete n) Has (λ S → things S , listing S) both both-has how-many counted public using (lower-bound)

open Sets

everything two-things : Members 3
everything = ((tt , true) , true) , true
two-things = ((tt , true) , true) , false

others : List (Members 3)
others = everything ∷ two-things ∷ two-things ∷ []

excess in-all : Nat
excess = all-met everything others - all-but-one (how-many everything) others
in-all = how-many (with-all everything others)

at-most : excess ≤ in-all
at-most = lower-bound everything others

strict : (excess ≡ 1) × (in-all ≡ 2)
strict = refl , refl
