{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22D, trees with one price. Every path through a block draws as many open keys as its
-- price says. So either no path of it halts, or all do, and then the halted ends are the ways
-- through the draws that were paid: 2^f for f units.
module CA22D.Priced where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Order using (each-++)
open import CA15C.Finite using (size)
open import CA18D.Word using (need ; length ; shut ; shut-more ; open-keys ; open-keysC ; open-keys-cong ; known)
open import CA18H.Lists using (size-++)
open import CA19B.Plan
open import CA19B.Table using (power)
open import CA20C.Assign using (fate ; fateC ; side)
open import CA20C.Ends
open import CA20C.Match using (halts)
open import CA20D.Account
open import CA20D.Flat using (is-left ; map-++)
open import CA22D.Stands

private variable
  A : Set

------------------------------------------------------------------------
-- Every path draws `c` open keys.

Zero : Nat → Set
Zero zero    = ⊤
Zero (suc _) = ⊥

Price  : Nat → Decisions → Tree A → Set
PriceC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Set
Price c δ (ret _)        = Zero c
Price c δ fail           = Zero c
Price c δ (choice i l r) = PriceC (decided i δ) c δ i l r
PriceC (just false) c       δ i l r = Price c δ l
PriceC (just true)  c       δ i l r = Price c δ r
PriceC nothing      zero    δ i l r = ⊥
PriceC nothing      (suc c) δ i l r = Price c ((i , false) ∷ δ) l × Price c ((i , true) ∷ δ) r

private
  at-price : {c d : Nat} (δ : Decisions) (t : Tree A) → c ≡ d → Price c δ t → Price d δ t
  at-price δ t refl p = p

  tested : (n : Nat) (gs : Guards n) (ρ : Bits n) (v : A) (δ : Decisions) → Price 0 δ (test n gs ρ (ret v))
  tested n []       ρ v δ = tt
  tested {A} n (g ∷ gs) ρ v δ = go (check n ρ g)
    where
    go : (b : Bool) → Price 0 δ (when b (test n gs ρ (ret v)))
    go true  = tested n gs ρ v δ
    go false = tt

  drawn : (n : Nat) (ks : Keys n) (δ : Decisions) (k : Bits n → Tree A) → ((ρ : Bits n) (δ : Decisions) → Price 0 δ (k ρ)) → Price (need n δ ks) δ (draw n ks k)
  drawn zero    _        δ k h = h tt δ
  drawn {A} (suc n) (i , is) δ k h = go (decided i δ)
    where
    L R : Tree A
    L = draw n is λ ρ → k (false , ρ)
    R = draw n is λ ρ → k (true , ρ)
    go : (m : Maybe Bool) → PriceC m (length (open-keysC (known m) n (shut δ) i is)) δ i L R
    go (just false) = drawn n is δ _ λ ρ → h (false , ρ)
    go (just true)  = drawn n is δ _ λ ρ → h (true , ρ)
    go nothing      = at-price _ L (less false) (drawn n is ((i , false) ∷ δ) _ λ ρ → h (false , ρ)) , at-price _ R (less true) (drawn n is ((i , true) ∷ δ) _ λ ρ → h (true , ρ))
      where
      less : (b : Bool) → need n ((i , b) ∷ δ) is ≡ length (open-keys n (λ j → sameID j i || shut δ j) is)
      less b = cong length (open-keys-cong n _ _ (shut-more i b δ) is)

-- A block has one price, and it is CA18D's, whatever its guards are.
block-price : (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) (δ : Decisions) → Price (need n δ ks) δ (tree (block n ks gs g))
block-price n ks gs g δ = drawn n ks δ _ λ ρ δ → tested n gs ρ (g ρ) δ

------------------------------------------------------------------------
-- One assignment halts exactly if the fuel is less than the price.

owing : Nat → Nat → Bool
owing c f = is-left (left-to-pay c f)

fate-priced  : (α : ID → Bool) (c f : Nat) (δ : Decisions) (t : Tree A) → Price c δ t → halts (snd (fate α f δ t)) ≡ owing c f
fate-pricedC : (α : ID → Bool) (m : Maybe Bool) (c f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → PriceC m c δ i l r → halts (snd (fateC α m f δ i l r)) ≡ owing c f
fate-priced α zero    f δ (ret _)        p  = refl
fate-priced α (suc c) f δ (ret _)        ()
fate-priced α zero    f δ fail           p  = refl
fate-priced α (suc c) f δ fail           ()
fate-priced α c       f δ (choice i l r) p  = fate-pricedC α (decided i δ) c f δ i l r p
fate-pricedC α (just false) c       f       δ i l r p       = fate-priced α c f δ l p
fate-pricedC α (just true)  c       f       δ i l r p       = fate-priced α c f δ r p
fate-pricedC α nothing      zero    f       δ i l r ()
fate-pricedC α nothing      (suc c) zero    δ i l r p       = refl
fate-pricedC α nothing      (suc c) (suc f) δ i l r (p , q) = go (α i)
  where
  go : (b : Bool) → halts (snd (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r))) ≡ owing c f
  go false = fate-priced α c f _ l p
  go true  = fate-priced α c f _ r q

------------------------------------------------------------------------
-- The ends

All-halted : List (End A) → Set
All-halted []       = ⊤
All-halted (e ∷ es) = (halts (snd e) ≡ true) × All-halted es

halted-++ : (es fs : List (End A)) → halted-routes (es ++ fs) ≡ halted-routes es ++ halted-routes fs
halted-++ es fs = each-++ (λ e → if-halted (snd e) (fst e)) es fs

halted-step : (i : ID) (b : Bool) (es : List (End A)) → halted-routes (map (step i b) es) ≡ map ((i , b) ∷_) (halted-routes es)
halted-step i b []                  = refl
halted-step i b ((r , won _) ∷ es)  = halted-step i b es
halted-step i b ((r , lost) ∷ es)   = halted-step i b es
halted-step i b ((r , halted) ∷ es) = cong (((i , b) ∷ r) ∷_) (halted-step i b es)

private
  two : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  all-++ : (es fs : List (End A)) → All-halted es → All-halted fs → All-halted (es ++ fs)
  all-++ []       fs h       k = k
  all-++ (e ∷ es) fs (h , j) k = h , all-++ es fs j k

  all-step : (i : ID) (b : Bool) (es : List (End A)) → All-halted es → All-halted (map (step i b) es)
  all-step i b []       h       = tt
  all-step i b (e ∷ es) (h , k) = h , all-step i b es k

  size-map : {B C : Set} (g : B → C) (xs : List B) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (x ∷ xs) = cong suc (size-map g xs)

-- Two parts of the ends of an open choice
sides-halted : (i : ID) (es fs : List (End A)) → halted-routes (map (step i false) es ++ map (step i true) fs)
             ≡ map ((i , false) ∷_) (halted-routes es) ++ map ((i , true) ∷_) (halted-routes fs)
sides-halted i es fs = trans (halted-++ (map (step i false) es) _) (two _++_ (halted-step i false es) (halted-step i true fs))

paid-ends  : (c f : Nat) (δ : Decisions) (t : Tree A) → Price c δ t → owing c f ≡ false → halted-routes (ends f δ t) ≡ []
paid-endsC : (m : Maybe Bool) (c f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → PriceC m c δ i l r → owing c f ≡ false → halted-routes (endsC m f δ i l r) ≡ []
paid-ends c f δ (ret _)        p o = refl
paid-ends c f δ fail           p o = refl
paid-ends c f δ (choice i l r) p o = paid-endsC (decided i δ) c f δ i l r p o
paid-endsC (just false) c       f       δ i l r p       o = paid-ends c f δ l p o
paid-endsC (just true)  c       f       δ i l r p       o = paid-ends c f δ r p o
paid-endsC nothing      zero    f       δ i l r ()
paid-endsC nothing      (suc c) zero    δ i l r p       ()
paid-endsC nothing      (suc c) (suc f) δ i l r (p , q) o = trans (sides-halted i (ends f _ l) _)
  (two _++_ (cong (map ((i , false) ∷_)) (paid-ends c f _ l p o)) (cong (map ((i , true) ∷_)) (paid-ends c f _ r q o)))

unpaid-ends  : (c f : Nat) (δ : Decisions) (t : Tree A) → Price c δ t → owing c f ≡ true → All-halted (ends f δ t) × (size (ends f δ t) ≡ power f)
unpaid-endsC : (m : Maybe Bool) (c f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → PriceC m c δ i l r → owing c f ≡ true
             → All-halted (endsC m f δ i l r) × (size (endsC m f δ i l r) ≡ power f)
unpaid-ends zero    f δ (ret _)        p  ()
unpaid-ends (suc c) f δ (ret _)        ()
unpaid-ends zero    f δ fail           p  ()
unpaid-ends (suc c) f δ fail           ()
unpaid-ends c       f δ (choice i l r) p  o = unpaid-endsC (decided i δ) c f δ i l r p o
unpaid-endsC (just false) c       f       δ i l r p       o = unpaid-ends c f δ l p o
unpaid-endsC (just true)  c       f       δ i l r p       o = unpaid-ends c f δ r p o
unpaid-endsC nothing      zero    f       δ i l r ()
unpaid-endsC nothing      (suc c) zero    δ i l r p       o = (refl , tt) , refl
unpaid-endsC nothing      (suc c) (suc f) δ i l r (p , q) o = let a , n = unpaid-ends c f _ l p o ; b , k = unpaid-ends c f _ r q o in
  all-++ (map (step i false) (ends f _ l)) _ (all-step i false _ a) (all-step i true _ b) ,
  trans (size-++ (map (step i false) (ends f _ l)) _) (two _+_ (trans (size-map _ (ends f _ l)) n) (trans (size-map _ (ends f _ r)) k))

-- Every halted end has its route in the list.
size-halted : (es : List (End A)) → All-halted es → size (halted-routes es) ≡ size es
size-halted []                  h        = refl
size-halted ((r , won _) ∷ es)  (() , _)
size-halted ((r , lost) ∷ es)   (() , _)
size-halted ((r , halted) ∷ es) (_ , h)  = cong suc (size-halted es h)
