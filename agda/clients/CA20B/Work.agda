{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20B, what both ways of running a plan do. Counted are the looks at a split's key, the
-- prices worked out for a block, and the calls of the solver. The counts stand beside the
-- outcome in one run, and the outcome is proved to be the uncounted one. The branches never do
-- less, and call the solver as often, if a price that is too high keeps it from being called.
module CA20B.Work where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA14C.Project using (size)
open import CA18D.Word using (need)
open import CA19B.Told using (solved ; paid)
open import CA19B.Plan
open import CA20B.Shared

private variable
  X : Set

record Noted (X : Set) : Set where
  constructor noted
  field
    given  : Outcome X
    looks  : Nat
    prices : Nat
    solves : Nat
open Noted public

nothing-done : Noted X
nothing-done = noted none 0 0 0

beside : Noted X → Noted X → Noted X
beside (noted o a b c) (noted p x y z) = noted (join o p) (a + x) (b + y) (c + z)

one-look : Noted X → Noted X
one-look (noted o a b c) = noted o (suc a) b c

priced : Bool → Nat
priced true  = 1
priced false = 0

------------------------------------------------------------------------
-- One walk

walked  : Blocks → Nat → Decisions → Plan X → Noted X
walkedC : Blocks → Maybe Bool → Nat → Decisions → ID → Plan X → Plan X → Noted X
walked s f δ (block n ks gs g) = noted (at-block s c δ n ks gs g) 0 1 (priced c)
  where c = enough (need n δ ks) f
walked s f δ (split i p q)     = one-look (walkedC s (decided i δ) f δ i p q)
walkedC s (just false) f       δ i p q = walked s f δ p
walkedC s (just true)  f       δ i p q = walked s f δ q
walkedC s nothing      zero    δ i p q = noted (outcome [] cut) 0 0 0
walkedC s nothing      (suc f) δ i p q = beside (walked s f ((i , false) ∷ δ) p) (walked s f ((i , true) ∷ δ) q)

private
  joined : {o o′ p p′ : Outcome X} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

walked-is  : (s : Blocks) (p : Plan X) (f : Nat) (δ : Decisions) → given (walked s f δ p) ≡ shared s f δ p
walked-isC : (s : Blocks) (m : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (p q : Plan X) → given (walkedC s m f δ i p q) ≡ sharedC s m f δ i p q
walked-is s (block n ks gs g) f δ = refl
walked-is s (split i p q)     f δ = walked-isC s (decided i δ) f δ i p q
walked-isC s (just false) f       δ i p q = walked-is s p f δ
walked-isC s (just true)  f       δ i p q = walked-is s q f δ
walked-isC s nothing      zero    δ i p q = refl
walked-isC s nothing      (suc f) δ i p q = joined (walked-is s p f _) (walked-is s q f _)

------------------------------------------------------------------------
-- One branch after the other, each one from the root. After a bit that is against a decision
-- `enter` doesn't look further.

steps  : Decisions → Route → Nat
stepsC : Maybe Bool → Decisions → ID → Bool → Route → Nat
steps-if : Bool → Decisions → Route → Nat
steps δ []            = 0
steps δ ((i , b) ∷ r) = suc (stepsC (decided i δ) δ i b r)
stepsC (just c) δ i b r = steps-if (same-bit c b) δ r
stepsC nothing  δ i b r = steps ((i , b) ∷ δ) r
steps-if true  δ r = steps δ r
steps-if false δ r = 0

prices-of : Entry → Nat
prices-of nothing  = 0
prices-of (just _) = 1

solves-of : Entry → Nat → (n : Nat) → Keys n → Nat
solves-of nothing        f n ks = 0
solves-of (just (t , δ)) f n ks = priced (enough (t + need n δ ks) f)

one-branch : Nat → Decisions → Branch X → Noted X
one-branch f δ β = noted (observed f δ β) (steps δ (route β)) (prices-of e) (solves-of e f (width β) (keys β))
  where e = enter δ (route β)

each-branch : Nat → Decisions → List (Branch X) → Noted X
each-branch f δ []       = nothing-done
each-branch f δ (β ∷ βs) = beside (one-branch f δ β) (each-branch f δ βs)

each-is : (f : Nat) (δ : Decisions) (βs : List (Branch X)) → given (each-branch f δ βs) ≡ all-observed f δ βs
each-is f δ []       = refl
each-is f δ (β ∷ βs) = joined refl (each-is f δ βs)

------------------------------------------------------------------------
-- Numbers

private
  plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  plus refl refl = refl

  then≤ : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  then≤ zero    b       c       p q = tt
  then≤ (suc a) (suc b) (suc c) p q = then≤ a b c p q

  ≤-more : (a b : Nat) → b ≤ a + b
  ≤-more zero    b = ≤-refl b
  ≤-more (suc a) b = then≤ b (a + b) (suc (a + b)) (≤-more a b) (≤-suc (a + b) (a + b) (≤-refl (a + b)))

  ≤-plus : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
  ≤-plus zero    b       c d p q = then≤ c d (b + d) q (≤-more b d)
  ≤-plus (suc a) (suc b) c d p q = ≤-plus a b c d p q

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  middle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  middle zero    b c d = trans (sym (+-assoc b c d)) (trans (plus (swap b c) refl) (+-assoc c b d))
    where
    swap : (b c : Nat) → b + c ≡ c + b
    swap b zero    = +-zero b
    swap b (suc c) = trans (+-suc b c) (cong suc (swap b c))
  middle (suc a) b c d = cong suc (middle a b c d)

------------------------------------------------------------------------
-- A sum over branches, and what a split does to it

  total : (Branch X → Nat) → List (Branch X) → Nat
  total h []       = 0
  total h (β ∷ βs) = h β + total h βs

  total-++ : (h : Branch X → Nat) (βs γs : List (Branch X)) → total h (βs ++ γs) ≡ total h βs + total h γs
  total-++ h []       γs = refl
  total-++ h (β ∷ βs) γs = trans (plus {h β} refl (total-++ h βs γs)) (sym (+-assoc (h β) _ _))

  total-map : (h k : Branch X → Nat) (v : Branch X → Branch X) → ((β : Branch X) → h (v β) ≡ k β) → (βs : List (Branch X)) → total h (map v βs) ≡ total k βs
  total-map h k v e []       = refl
  total-map h k v e (β ∷ βs) = plus (e β) (total-map h k v e βs)

  total-suc : (h : Branch X → Nat) (βs : List (Branch X)) → total (λ β → suc (h β)) βs ≡ size βs + total h βs
  total-suc h []       = refl
  total-suc h (β ∷ βs) = cong suc (trans (plus {h β} refl (total-suc h βs)) (trans (sym (+-assoc (h β) (size βs) _)) (trans (plus (swap (h β) (size βs)) refl) (+-assoc (size βs) (h β) _))))
    where
    swap : (b c : Nat) → b + c ≡ c + b
    swap b zero    = +-zero b
    swap b (suc c) = trans (+-suc b c) (cong suc (swap b c))

  total-none : (βs : List (Branch X)) → total (λ _ → 0) βs ≡ 0
  total-none []       = refl
  total-none (β ∷ βs) = total-none βs

  some-branch : (p : Plan X) → 1 ≤ size (branches p)
  some-branch (block n ks gs g) = tt
  some-branch (split i p q)     = here (branches p) (some-branch p)
    where
    here : (βs : List (Branch _)) → 1 ≤ size βs → 1 ≤ size (map (via i false) βs ++ map (via i true) (branches q))
    here (β ∷ βs) _ = tt

  looks-at : Decisions → Branch X → Nat
  looks-at δ β = steps δ (route β)
  prices-at : Decisions → Branch X → Nat
  prices-at δ β = prices-of (enter δ (route β))
  solves-at : Nat → Decisions → Branch X → Nat
  solves-at f δ β = solves-of (enter δ (route β)) f (width β) (keys β)

  as-looks : (f : Nat) (δ : Decisions) (βs : List (Branch X)) → looks (each-branch f δ βs) ≡ total (looks-at δ) βs
  as-looks f δ []       = refl
  as-looks f δ (β ∷ βs) = plus {looks-at δ β} refl (as-looks f δ βs)
  as-prices : (f : Nat) (δ : Decisions) (βs : List (Branch X)) → prices (each-branch f δ βs) ≡ total (prices-at δ) βs
  as-prices f δ []       = refl
  as-prices f δ (β ∷ βs) = plus {prices-at δ β} refl (as-prices f δ βs)
  as-solves : (f : Nat) (δ : Decisions) (βs : List (Branch X)) → solves (each-branch f δ βs) ≡ total (solves-at f δ) βs
  as-solves f δ []       = refl
  as-solves f δ (β ∷ βs) = plus {solves-at f δ β} refl (as-solves f δ βs)

  -- Both sides of a split, where each branch has one bit more
  over-split : (h k k′ : Branch X → Nat) (i : ID) (βs γs : List (Branch X))
             → ((β : Branch X) → h (via i false β) ≡ k β) → ((β : Branch X) → h (via i true β) ≡ k′ β)
             → total h (map (via i false) βs ++ map (via i true) γs) ≡ total k βs + total k′ γs
  over-split h k k′ i βs γs e e′ = trans (total-++ h (map (via i false) βs) _) (plus (total-map h k _ e βs) (total-map h k′ _ e′ γs))

------------------------------------------------------------------------
-- Looks: one walk never has more

module _ {X : Set} (s : Blocks) where

  private
    fewer-looks : (p : Plan X) (f : Nat) (δ : Decisions) → looks (walked s f δ p) ≤ total (looks-at δ) (branches p)
    fewer-looks (block n ks gs g) f δ = tt
    fewer-looks (split i p q)     f δ = go (decided i δ) refl f
      where
      P = branches p
      Q = branches q
      go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → suc (looks (walkedC s m f δ i p q)) ≤ total (looks-at δ) (map (via i false) P ++ map (via i true) Q)
      go (just false) u f = subst (suc (looks (walked s f δ p)) ≤_)
        (sym (trans (over-split (looks-at δ) (λ β → suc (looks-at δ β)) (λ _ → 1) i P Q (λ β → cong (λ m → suc (stepsC m δ i false (route β))) u) (λ β → cong (λ m → suc (stepsC m δ i true (route β))) u))
          (plus (total-suc (looks-at δ) P) refl)))
        (then≤ (suc (looks (walked s f δ p))) (size P + total (looks-at δ) P) (size P + total (looks-at δ) P + total (λ _ → 1) Q)
          (≤-plus 1 (size P) (looks (walked s f δ p)) (total (looks-at δ) P) (some-branch p) (fewer-looks p f δ))
          (subst (_≤ (size P + total (looks-at δ) P) + total (λ _ → 1) Q) (+-zero (size P + total (looks-at δ) P)) (≤-plus (size P + total (looks-at δ) P) (size P + total (looks-at δ) P) 0 (total (λ _ → 1) Q) (≤-refl (size P + total (looks-at δ) P)) tt)))
      go (just true)  u f = subst (suc (looks (walked s f δ q)) ≤_)
        (sym (trans (over-split (looks-at δ) (λ _ → 1) (λ β → suc (looks-at δ β)) i P Q (λ β → cong (λ m → suc (stepsC m δ i false (route β))) u) (λ β → cong (λ m → suc (stepsC m δ i true (route β))) u))
          (plus {total (λ _ → 1) P} refl (total-suc (looks-at δ) Q))))
        (then≤ (suc (looks (walked s f δ q))) (size Q + total (looks-at δ) Q) (total (λ _ → 1) P + (size Q + total (looks-at δ) Q))
          (≤-plus 1 (size Q) (looks (walked s f δ q)) (total (looks-at δ) Q) (some-branch q) (fewer-looks q f δ))
          (≤-more (total (λ _ → 1) P) (size Q + total (looks-at δ) Q)))
      go nothing      u f = subst (suc (looks (walkedC s nothing f δ i p q)) ≤_)
        (sym (trans (over-split (looks-at δ) (λ β → suc (looks-at L β)) (λ β → suc (looks-at R β)) i P Q (λ β → cong (λ m → suc (stepsC m δ i false (route β))) u) (λ β → cong (λ m → suc (stepsC m δ i true (route β))) u))
          (trans (plus (total-suc (looks-at L) P) (total-suc (looks-at R) Q)) (middle (size P) _ (size Q) _))))
        (≤-plus 1 (size P + size Q) (looks (walkedC s nothing f δ i p q)) (total (looks-at L) P + total (looks-at R) Q) (then≤ 1 (size P) (size P + size Q) (some-branch p) (subst (_≤ size P + size Q) (+-zero (size P)) (≤-plus (size P) (size P) 0 (size Q) (≤-refl (size P)) tt))) (below f))
        where
        L = (i , false) ∷ δ
        R = (i , true) ∷ δ
        below : (f : Nat) → looks (walkedC s nothing f δ i p q) ≤ total (looks-at L) P + total (looks-at R) Q
        below zero    = tt
        below (suc f) = ≤-plus (looks (walked s f L p)) (total (looks-at L) P) (looks (walked s f R q)) (total (looks-at R) Q) (fewer-looks p f L) (fewer-looks q f R)

    fewer-prices : (p : Plan X) (f : Nat) (δ : Decisions) → prices (walked s f δ p) ≤ total (prices-at δ) (branches p)
    fewer-prices (block n ks gs g) f δ = tt
    fewer-prices (split i p q)     f δ = go (decided i δ) refl f
      where
      P = branches p
      Q = branches q
      at : (b : Bool) {m : Maybe Bool} → decided i δ ≡ m → (β : Branch X) → prices-at δ (via i b β) ≡ prices-of (enterC m δ i b (route β))
      at b u β = cong (λ m → prices-of (enterC m δ i b (route β))) u
      paid-once : (e : Entry) → prices-of (one-more e) ≡ prices-of e
      paid-once nothing  = refl
      paid-once (just _) = refl
      go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → prices (walkedC s m f δ i p q) ≤ total (prices-at δ) (map (via i false) P ++ map (via i true) Q)
      go (just false) u f = subst (prices (walked s f δ p) ≤_)
        (sym (trans (over-split (prices-at δ) (prices-at δ) (λ _ → 0) i P Q (at false u) (at true u)) (trans (plus {total (prices-at δ) P} refl (total-none Q)) (+-zero _)))) (fewer-prices p f δ)
      go (just true)  u f = subst (prices (walked s f δ q) ≤_)
        (sym (trans (over-split (prices-at δ) (λ _ → 0) (prices-at δ) i P Q (at false u) (at true u)) (plus (total-none P) refl))) (fewer-prices q f δ)
      go nothing      u zero    = tt
      go nothing      u (suc f) = subst (prices (walkedC s nothing (suc f) δ i p q) ≤_)
        (sym (over-split (prices-at δ) (prices-at ((i , false) ∷ δ)) (prices-at ((i , true) ∷ δ)) i P Q
          (λ β → trans (at false u β) (paid-once (enter ((i , false) ∷ δ) (route β)))) (λ β → trans (at true u β) (paid-once (enter ((i , true) ∷ δ) (route β))))))
        (≤-plus (prices (walked s f ((i , false) ∷ δ) p)) (total (prices-at ((i , false) ∷ δ)) P) (prices (walked s f ((i , true) ∷ δ) q)) (total (prices-at ((i , true) ∷ δ)) Q)
          (fewer-prices p f ((i , false) ∷ δ)) (fewer-prices q f ((i , true) ∷ δ)))

    as-many : (p : Plan X) (f : Nat) (δ : Decisions) → solves (walked s f δ p) ≡ total (solves-at f δ) (branches p)
    as-many (block n ks gs g) f δ = sym (+-zero _)
    as-many (split i p q)     f δ = go (decided i δ) refl f
      where
      P = branches p
      Q = branches q
      at : (f : Nat) (b : Bool) {m : Maybe Bool} → decided i δ ≡ m → (β : Branch X) → solves-at f δ (via i b β) ≡ solves-of (enterC m δ i b (route β)) f (width β) (keys β)
      at f b u β = cong (λ m → solves-of (enterC m δ i b (route β)) f (width β) (keys β)) u
      unit : (f : Nat) (e : Entry) (n : Nat) (ks : Keys n) → solves-of (one-more e) (suc f) n ks ≡ solves-of e f n ks
      unit f nothing        n ks = refl
      unit f (just (t , ε)) n ks with ≤-or-more (t + need n ε ks) f
      ... | inl _ = refl
      ... | inr _ = refl
      no-unit : (e : Entry) (n : Nat) (ks : Keys n) → solves-of (one-more e) 0 n ks ≡ 0
      no-unit nothing  n ks = refl
      no-unit (just _) n ks = refl
      go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → solves (walkedC s m f δ i p q) ≡ total (solves-at f δ) (map (via i false) P ++ map (via i true) Q)
      go (just false) u f = trans (as-many p f δ) (sym (trans (over-split (solves-at f δ) (solves-at f δ) (λ _ → 0) i P Q (at f false u) (at f true u)) (trans (plus {total (solves-at f δ) P} refl (total-none Q)) (+-zero _))))
      go (just true)  u f = trans (as-many q f δ) (sym (trans (over-split (solves-at f δ) (λ _ → 0) (solves-at f δ) i P Q (at f false u) (at f true u)) (plus (total-none P) refl)))
      go nothing      u zero    = sym (trans (over-split (solves-at 0 δ) (λ _ → 0) (λ _ → 0) i P Q
        (λ β → trans (at 0 false u β) (no-unit (enter ((i , false) ∷ δ) (route β)) (width β) (keys β))) (λ β → trans (at 0 true u β) (no-unit (enter ((i , true) ∷ δ) (route β)) (width β) (keys β))))
        (plus (total-none P) (total-none Q)))
      go nothing      u (suc f) = trans (plus (as-many p f _) (as-many q f _)) (sym (over-split (solves-at (suc f) δ) (solves-at f ((i , false) ∷ δ)) (solves-at f ((i , true) ∷ δ)) i P Q
        (λ β → trans (at (suc f) false u β) (unit f (enter ((i , false) ∷ δ) (route β)) (width β) (keys β))) (λ β → trans (at (suc f) true u β) (unit f (enter ((i , true) ∷ δ) (route β)) (width β) (keys β)))))

  looks-≤ : (p : Plan X) (f : Nat) (δ : Decisions) → looks (walked s f δ p) ≤ looks (each-branch f δ (branches p))
  looks-≤ p f δ = subst (looks (walked s f δ p) ≤_) (sym (as-looks f δ (branches p))) (fewer-looks p f δ)

  prices-≤ : (p : Plan X) (f : Nat) (δ : Decisions) → prices (walked s f δ p) ≤ prices (each-branch f δ (branches p))
  prices-≤ p f δ = subst (prices (walked s f δ p) ≤_) (sym (as-prices f δ (branches p))) (fewer-prices p f δ)

  solves-≡ : (p : Plan X) (f : Nat) (δ : Decisions) → solves (walked s f δ p) ≡ solves (each-branch f δ (branches p))
  solves-≡ p f δ = trans (as-many p f δ) (sym (as-solves f δ (branches p)))

  -- And never more than the plan has splits
  splits : Plan X → Nat
  splits (block _ _ _ _) = 0
  splits (split _ p q)   = suc (splits p + splits q)

  looks-splits : (p : Plan X) (f : Nat) (δ : Decisions) → looks (walked s f δ p) ≤ splits p
  looks-splits (block n ks gs g) f δ = tt
  looks-splits (split i p q)     f δ = go (decided i δ) f
    where
    go : (m : Maybe Bool) (f : Nat) → looks (walkedC s m f δ i p q) ≤ splits p + splits q
    go (just false) f       = subst (_≤ splits p + splits q) (+-zero (looks (walked s f δ p))) (≤-plus (looks (walked s f δ p)) (splits p) 0 (splits q) (looks-splits p f δ) tt)
    go (just true)  f       = ≤-plus 0 (splits p) (looks (walked s f δ q)) (splits q) tt (looks-splits q f δ)
    go nothing      zero    = tt
    go nothing      (suc f) = ≤-plus (looks (walked s f ((i , false) ∷ δ) p)) (splits p) (looks (walked s f ((i , true) ∷ δ) q)) (splits q)
      (looks-splits p f ((i , false) ∷ δ)) (looks-splits q f ((i , true) ∷ δ))
