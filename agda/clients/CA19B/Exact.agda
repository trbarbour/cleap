{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19B, the theorem: for every plan, all keys, earlier decisions and fuel, the search and
-- the store have the same outcome. That is the answers in order, with repetitions, and the status.
module CA19B.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA18D.Word using (need)
open import CA19B.Told
open import CA19B.Plan

private variable
  A : Set

private
  joined : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  with-answers : {xs ys : List A} {s : Status} → xs ≡ ys → outcome xs s ≡ outcome ys s
  with-answers refl = refl

  join-assoc : (o p q : Outcome A) → join (join o p) q ≡ join o (join p q)
  join-assoc (outcome xs exhausted) (outcome ys t) (outcome zs u) = with-answers (++-assoc xs ys zs)
  join-assoc (outcome xs cut)       (outcome ys t) (outcome zs u) = with-answers (++-assoc xs ys zs)

  join-none : (o : Outcome A) → join o none ≡ o
  join-none (outcome xs s) = both-ends (nil xs) (last s)
    where
    nil : (xs : List _) → xs ++ [] ≡ xs
    nil []       = refl
    nil (x ∷ xs) = cong (x ∷_) (nil xs)
    last : (s : Status) → both s exhausted ≡ s
    last exhausted = refl
    last cut       = refl
    both-ends : {xs ys : List _} {s t : Status} → xs ≡ ys → s ≡ t → outcome xs s ≡ outcome ys t
    both-ends refl refl = refl

------------------------------------------------------------------------
-- Lists of branches

all-++ : (f : Nat) (δ : Decisions) (βs γs : List (Branch A)) → all-observed f δ (βs ++ γs) ≡ join (all-observed f δ βs) (all-observed f δ γs)
all-++ f δ []       γs = refl
all-++ f δ (β ∷ βs) γs = trans (joined refl (all-++ f δ βs γs)) (sym (join-assoc (observed f δ β) _ _))

is-just : Entry → Bool
is-just nothing  = false
is-just (just _) = true

can-enter : Decisions → List (Branch A) → Bool
can-enter δ []       = false
can-enter δ (β ∷ βs) = is-just (enter δ (route β)) || can-enter δ βs

unpaid : Bool → Outcome A
unpaid true  = outcome [] cut
unpaid false = none

module _ {A : Set} (i : ID) (δ : Decisions) where

  private
    all-via : (f f′ : Nat) (δ′ : Decisions) (b : Bool) → ((β : Branch A) → observed f δ (via i b β) ≡ observed f′ δ′ β)
            → (βs : List (Branch A)) → all-observed f δ (map (via i b) βs) ≡ all-observed f′ δ′ βs
    all-via f f′ δ′ b e []       = refl
    all-via f f′ δ′ b e (β ∷ βs) = joined (e β) (all-via f f′ δ′ b e βs)

    entry : {m : Maybe Bool} → decided i δ ≡ m → (f : Nat) (b : Bool) (β : Branch A) → observed f δ (via i b β) ≡ entered (enterC m δ i b (route β)) f (width β) (keys β) (guards β) (result β)
    entry u f b β = cong (λ m → entered (enterC m δ i b (route β)) f (width β) (keys β) (guards β) (result β)) u

  -- The bit was decided before: that side for nothing, and the other side isn't there.
  kept : (b : Bool) → decided i δ ≡ just b → (f : Nat) (βs : List (Branch A)) → all-observed f δ (map (via i b) βs) ≡ all-observed f δ βs
  kept false u f = all-via f f δ false (entry u f false)
  kept true  u f = all-via f f δ true  (entry u f true)

  lost : (b : Bool) → decided i δ ≡ just (flip b) → (f : Nat) (βs : List (Branch A)) → all-observed f δ (map (via i b) βs) ≡ none
  lost b     u f []       = refl
  lost false u f (β ∷ βs) = joined (entry u f false β) (lost false u f βs)
  lost true  u f (β ∷ βs) = joined (entry u f true β) (lost true u f βs)

  -- The key was open: one unit for every branch.
  drawn : decided i δ ≡ nothing → (f : Nat) (b : Bool) (βs : List (Branch A))
        → all-observed (suc f) δ (map (via i b) βs) ≡ all-observed f ((i , b) ∷ δ) βs
  drawn u f b = all-via (suc f) f ((i , b) ∷ δ) b λ β → trans (entry u (suc f) b β) (unit (enter ((i , b) ∷ δ) (route β)) β)
    where
    paid-suc : (n f : Nat) (xs : List A) → paid (suc n) (suc f) xs ≡ paid n f xs
    paid-suc n f xs with ≤-or-more n f
    ... | inl _ = refl
    ... | inr _ = refl
    unit : (e : Entry) (β : Branch A) → entered (one-more e) (suc f) (width β) (keys β) (guards β) (result β) ≡ entered e f (width β) (keys β) (guards β) (result β)
    unit nothing        β = refl
    unit (just (t , ε)) β = paid-suc (t + need (width β) ε (keys β)) f _

  -- Without that unit: a cut if some branch can be entered at all.
  no-unit : decided i δ ≡ nothing → (b : Bool) (βs : List (Branch A)) → all-observed zero δ (map (via i b) βs) ≡ unpaid (can-enter ((i , b) ∷ δ) βs)
  no-unit u b []       = refl
  no-unit u b (β ∷ βs) = trans (joined (entry u zero b β) (no-unit u b βs)) (here (enter ((i , b) ∷ δ) (route β)) refl)
    where
    here : (e : Entry) → enter ((i , b) ∷ δ) (route β) ≡ e
         → join (entered (one-more e) zero (width β) (keys β) (guards β) (result β)) (unpaid (can-enter ((i , b) ∷ δ) βs)) ≡ unpaid (can-enter ((i , b) ∷ δ) (β ∷ βs))
    here nothing  v rewrite v = none-join (can-enter ((i , b) ∷ δ) βs)
      where
      none-join : (c : Bool) → join {A} none (unpaid c) ≡ unpaid c
      none-join true  = refl
      none-join false = refl
    here (just _) v rewrite v = cut-join (can-enter ((i , b) ∷ δ) βs)
      where
      cut-join : (c : Bool) → join {A} (outcome [] cut) (unpaid c) ≡ outcome [] cut
      cut-join true  = refl
      cut-join false = refl

------------------------------------------------------------------------
-- The theorem, by induction on the plan

private
  or-true : (a : Bool) {b : Bool} → b ≡ true → (a || b) ≡ true
  or-true true  e = refl
  or-true false e = e

-- Some branch can always be entered.
entered-some : {A : Set} (δ : Decisions) (p : Plan A) → can-enter δ (branches p) ≡ true
entered-some {A} δ (block n ks gs g) = refl
entered-some {A} δ (split j p q)     = go (decided j δ) refl
  where
  first-of : (βs γs : List (Branch A)) → can-enter δ βs ≡ true → can-enter δ (βs ++ γs) ≡ true
  first-of []       γs ()
  first-of (β ∷ βs) γs e with enter δ (route β)
  ... | just _  = refl
  ... | nothing = first-of βs γs e
  second-of : (βs γs : List (Branch A)) → can-enter δ γs ≡ true → can-enter δ (βs ++ γs) ≡ true
  second-of []       γs e = e
  second-of (β ∷ βs) γs e = or-true _ (second-of βs γs e)
  followed : (b : Bool) → decided j δ ≡ just b → (βs : List (Branch A)) → can-enter δ (map (via j b) βs) ≡ can-enter δ βs
  followed b     u []       = refl
  followed false u (β ∷ βs) rewrite u | followed false u βs = refl
  followed true  u (β ∷ βs) rewrite u | followed true  u βs = refl
  opened : decided j δ ≡ nothing → (b : Bool) (βs : List (Branch A)) → can-enter δ (map (via j b) βs) ≡ can-enter ((j , b) ∷ δ) βs
  opened u b []       = refl
  opened u b (β ∷ βs) rewrite u | opened u b βs with enter ((j , b) ∷ δ) (route β)
  ... | nothing = refl
  ... | just _  = refl
  go : (m : Maybe Bool) → decided j δ ≡ m → can-enter δ (map (via j false) (branches p) ++ map (via j true) (branches q)) ≡ true
  go (just false) u = first-of  (map (via j false) (branches p)) _ (trans (followed false u (branches p)) (entered-some {A} δ p))
  go (just true)  u = second-of (map (via j false) (branches p)) _ (trans (followed true  u (branches q)) (entered-some {A} δ q))
  go nothing      u = first-of  (map (via j false) (branches p)) _ (trans (opened u false (branches p)) (entered-some ((j , false) ∷ δ) p))

exact-plan : {A : Set} (p : Plan A) (f : Nat) (δ : Decisions) → search f δ (tree p) ≡ from-store f δ p
exact-plan (block n ks gs g) f δ = trans (fixed-word n f δ ks gs g) (sym (join-none _))
exact-plan {A} (split i p q) f δ = trans (go (decided i δ) refl f) (sym (all-++ f δ (map (via i false) (branches p)) _))
  where
  go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat)
     → searchC m f δ i (tree p) (tree q) ≡ join (all-observed f δ (map (via i false) (branches p))) (all-observed f δ (map (via i true) (branches q)))
  go (just false) u f = trans (exact-plan p f δ) (trans (sym (join-none _)) (joined (sym (kept i δ false u f (branches p))) (sym (lost i δ true u f (branches q)))))
  go (just true)  u f = trans (exact-plan q f δ) (joined (sym (lost i δ false u f (branches p))) (sym (kept i δ true u f (branches q))))
  go nothing      u (suc f) = joined (trans (exact-plan p f _) (sym (drawn i δ u f false (branches p)))) (trans (exact-plan q f _) (sym (drawn i δ u f true (branches q))))
  go nothing      u zero    = joined (stops false p) (stops true q)
    where
    stops : (b : Bool) (p : Plan A) → outcome [] cut ≡ all-observed zero δ (map (via i b) (branches p))
    stops b p = sym (trans (no-unit i δ u b (branches p)) (cong unpaid (entered-some ((i , b) ∷ δ) p)))

------------------------------------------------------------------------
-- Every tree is the tree of a plan, so nothing is left out. In this form each path has a branch
-- of its own, and the store only finds out whether it fails.

-- `spare` is for a failure: a block names a result even if its guards never hold.
as-plan : A → Tree A → Plan A
as-plan spare (ret v)        = block 0 tt [] λ _ → v
as-plan spare (choice i l r) = split i (as-plan spare l) (as-plan spare r)
as-plan spare fail           = block 0 tt (bit true ≐ bit false ∷ []) λ _ → spare

as-plan-tree : (spare : A) (t : Tree A) → tree (as-plan spare t) ≡ t
as-plan-tree spare (ret v)        = refl
as-plan-tree spare (choice i l r) = sides (as-plan-tree spare l) (as-plan-tree spare r)
  where
  sides : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  sides refl refl = refl
as-plan-tree spare fail           = refl

any-tree : (spare : A) (t : Tree A) (f : Nat) (δ : Decisions) → search f δ t ≡ from-store f δ (as-plan spare t)
any-tree spare t f δ = trans (cong (search f δ) (sym (as-plan-tree spare t))) (exact-plan (as-plan spare t) f δ)
