{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21H, an unpaid block of CA19B. The search halts in it at 2^f prefixes, one for each
-- way through the f draws that were paid. CA19B lists the block once, with one price. The link
-- is that every one of the prefixes still owes the same number of units: the price less f.
module CA21H.Block where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Contract using (≤-or-more)
open import CA18D.Word using (need ; length ; shut ; shut-more ; open-keys ; open-keysC ; open-keys-cong ; known)
open import CA19B.Plan
open import CA19B.Table using (power)
open import CA19B.Words using (stopped ; affordable)
open import CA21H.Refine

private variable
  A : Set

------------------------------------------------------------------------
-- A tree with one price: every path through it draws `c` open keys.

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
  drawn {A} (suc n) (i , is) δ k h = go (decided i δ) refl
    where
    L R : Tree A
    L = draw n is λ ρ → k (false , ρ)
    R = draw n is λ ρ → k (true , ρ)
    go : (m : Maybe Bool) → decided i δ ≡ m → PriceC m (length (open-keysC (known m) n (shut δ) i is)) δ i L R
    go (just false) u = drawn n is δ _ λ ρ → h (false , ρ)
    go (just true)  u = drawn n is δ _ λ ρ → h (true , ρ)
    go nothing      u = at-price _ L (less false) (drawn n is ((i , false) ∷ δ) _ λ ρ → h (false , ρ)) , at-price _ R (less true) (drawn n is ((i , true) ∷ δ) _ λ ρ → h (true , ρ))
      where
      less : (b : Bool) → need n ((i , b) ∷ δ) is ≡ length (open-keys n (λ j → sameID j i || shut δ j) is)
      less b = cong length (open-keys-cong n _ _ (shut-more i b δ) is)

-- A block has one price, and it is CA18D's, whatever its guards are.
block-price : (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) (δ : Decisions) → Price (need n δ ks) δ (tree (block n ks gs g))
block-price n ks gs g δ = drawn n ks δ _ λ ρ δ → tested n gs ρ (g ρ) δ

------------------------------------------------------------------------
-- Ends that owe, and ends that owe nothing

Owes : Nat → Rich A → Set
Owes m (r , ended _)         = ⊥
Owes m (r , open-at δ i l u) = PriceC nothing m δ i l u

Over : Rich A → Set
Over (r , ended _)         = ⊤
Over (r , open-at _ _ _ _) = ⊥

Every-end : (Rich A → Set) → List (Rich A) → Set
Every-end P []       = ⊤
Every-end P (e ∷ es) = P e × Every-end P es

private
  every-++ : (P : Rich A → Set) (es fs : List (Rich A)) → Every-end P es → Every-end P fs → Every-end P (es ++ fs)
  every-++ P []       fs h       k = k
  every-++ P (e ∷ es) fs (h , j) k = h , every-++ P es fs j k

  every-map : (P : Rich A → Set) (g : Rich A → Rich A) → ((e : Rich A) → P e → P (g e)) → (es : List (Rich A)) → Every-end P es → Every-end P (map g es)
  every-map P g s []       h       = tt
  every-map P g s (e ∷ es) (h , k) = s e h , every-map P g s es k

  -- Neither says anything of the route.
  owes-anywhere : (m : Nat) (r : Route) (r′ : Route) (s : State A) → Owes m (r , s) → Owes m (r′ , s)
  owes-anywhere m r r′ (open-at _ _ _ _) p = p
  over-anywhere : (r r′ : Route) (s : State A) → Over (r , s) → Over (r′ , s)
  over-anywhere r r′ (ended _) p = tt

  length-++ : (es fs : List (Rich A)) → length (es ++ fs) ≡ length es + length fs
  length-++ []       fs = refl
  length-++ (e ∷ es) fs = cong suc (length-++ es fs)

  length-map : (g : Rich A → Rich A) (es : List (Rich A)) → length (map g es) ≡ length es
  length-map g []       = refl
  length-map g (e ∷ es) = cong suc (length-map g es)

  add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  add refl refl = refl

-- With less fuel than the price, every end is halted, there are 2^f, and all owe the rest.
too-little  : (f m : Nat) (δ : Decisions) (t : Tree A) → Price (f + suc m) δ t → Every-end (Owes (suc m)) (rich f δ t) × (length (rich f δ t) ≡ power f)
too-littleC : (c : Maybe Bool) (f m : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → PriceC c (f + suc m) δ i l r
            → Every-end (Owes (suc m)) (richC c f δ i l r) × (length (richC c f δ i l r) ≡ power f)
too-little zero    m δ (ret v) ()
too-little (suc f) m δ (ret v) ()
too-little zero    m δ fail ()
too-little (suc f) m δ fail ()
too-little f m δ (choice i l r) p = too-littleC (decided i δ) f m δ i l r p
too-littleC (just false) f       m δ i l r p       = too-little f m δ l p
too-littleC (just true)  f       m δ i l r p       = too-little f m δ r p
too-littleC nothing      zero    m δ i l r p       = (p , tt) , refl
too-littleC nothing      (suc f) m δ i l r (p , q) = let a , n = too-little f m _ l p ; b , k = too-little f m _ r q in
  every-++ _ (map (add-step i false) (rich f _ l)) _ (every-map _ (add-step i false) (λ { (r , s) → owes-anywhere (suc m) r _ s }) _ a) (every-map _ (add-step i true) (λ { (r , s) → owes-anywhere (suc m) r _ s }) _ b) ,
  trans (length-++ (map (add-step i false) (rich f _ l)) _) (add (trans (length-map (add-step i false) (rich f _ l)) n) (trans (length-map (add-step i true) (rich f _ r)) k))

-- With the price or more, no end is halted.
enough  : (c k : Nat) (δ : Decisions) (t : Tree A) → Price c δ t → Every-end Over (rich (c + k) δ t)
enoughC : (b : Maybe Bool) (c k : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → PriceC b c δ i l r → Every-end Over (richC b (c + k) δ i l r)
enough c k δ (ret v)        p = tt , tt
enough c k δ fail           p = tt , tt
enough c k δ (choice i l r) p = enoughC (decided i δ) c k δ i l r p
enoughC (just false) c       k δ i l r p       = enough c k δ l p
enoughC (just true)  c       k δ i l r p       = enough c k δ r p
enoughC nothing      zero    k δ i l r ()
enoughC nothing      (suc c) k δ i l r (p , q) = every-++ _ (map (add-step i false) (rich (c + k) _ l)) _
  (every-map _ (add-step i false) (λ { (r , s) → over-anywhere r _ s }) _ (enough c k _ l p)) (every-map _ (add-step i true) (λ { (r , s) → over-anywhere r _ s }) _ (enough c k _ r q))

------------------------------------------------------------------------
-- The block

private
  too-dear : (f m : Nat) → affordable (f + suc m) f ≡ false
  too-dear zero    m = refl
  too-dear (suc f) m = trans (same (≤-or-more (f + suc m) f)) (too-dear f m)
    where
    same : (c : _) → affordable (suc (f + suc m)) (suc f) ≡ affordable (f + suc m) f
    same _ with ≤-or-more (f + suc m) f
    ... | inl _ = refl
    ... | inr _ = refl

-- `suc m` units are missing. CA19B lists one stopped branch. The search has 2^f prefixes, and
-- each one of them owes `suc m`.
unpaid-block : (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) (δ : Decisions) (f m : Nat) → need n δ ks ≡ f + suc m
             → (length (stopped f δ (block n ks gs g)) ≡ 1)
             × ((length (rich f δ (tree (block n ks gs g))) ≡ power f) × Every-end (Owes (suc m)) (rich f δ (tree (block n ks gs g))))
unpaid-block n ks gs g δ f m e = one (affordable (need n δ ks) f) (trans (cong (λ c → affordable c f) e) (too-dear f m)) , snd all , fst all
  where
  all = too-little f m δ (tree (block n ks gs g)) (at-price δ (tree (block n ks gs g)) e (block-price n ks gs g δ))
  one : (b : Bool) → b ≡ false → length (keep-if (flip b) (branch [] n ks gs g) []) ≡ 1
  one false _ = refl
  one true  ()

-- What a prefix owes is what it takes. Less leaves each new end halted, and that much or more
-- finishes all of them.
owing-less : (g m : Nat) (e : Rich A) → Owes (g + suc m) e → Every-end (Owes (suc m)) (go-on g e) × (length (go-on g e) ≡ power g)
owing-less g m (r , open-at δ i l u) p = let a , n = too-littleC nothing g m δ i l u p in
  every-map _ (behind r) (λ { (r′ , s) → owes-anywhere (suc m) r′ _ s }) _ a , trans (length-map (behind r) _) n

owing-paid : (m k : Nat) (e : Rich A) → Owes m e → Every-end Over (go-on (m + k) e)
owing-paid m k (r , open-at δ i l u) p = every-map _ (behind r) (λ { (r′ , s) → over-anywhere r′ _ s }) _ (enoughC nothing m k δ i l u p)
