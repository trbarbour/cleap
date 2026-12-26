{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22E, the first answers of a plan and why it stopped. The walk is CA20B's with a quota.
-- When the quota is used up, nothing more is looked at: no sibling, no price, no block.
module CA22E.Prefix where

open import Kics.Base
open import Kics.Bag using (_≅_ ; sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word using (need)
open import CA19B.Plan
open import CA20B.Shared

private variable
  X : Set

------------------------------------------------------------------------
-- A page. `filled` says that the quota was reached, and nothing about what comes after.
-- `ended` says that the plan was walked to its end, and gives its status. Its number is one less
-- than the answers that would still have had room.

data Stop : Set where
  filled : Stop
  ended  : Nat → Status → Stop

record Page (X : Set) : Set where
  constructor page
  field
    front : List X
    stop  : Stop
open Page public

-- What a page of the finished outcome would be: this is the specification.
few : Nat → List X → List X
few zero    xs       = []
few (suc k) []       = []
few (suc k) (x ∷ xs) = x ∷ few k xs

room : Nat → List X → Nat
room zero    xs       = zero
room (suc k) []       = suc k
room (suc k) (x ∷ xs) = room k xs

stop-at : Nat → Status → Stop
stop-at zero    s = filled
stop-at (suc j) s = ended j s

page-of : Nat → Outcome X → Page X
page-of k (outcome xs s) = page (few k xs) (stop-at (room k xs) s)

------------------------------------------------------------------------
-- The walk

-- A cut on the left is remembered, and it is told only if the end is reached.
worse : Status → Stop → Stop
worse s filled      = filled
worse s (ended j t) = ended j (both s t)

behind : List X → Status → Page X → Page X
behind xs s (page ys t) = page (xs ++ ys) (worse s t)

-- The rest is an argument, and `filled` doesn't use it.
onward : Page X → (Nat → Page X) → Page X
onward (page xs filled)      rest = page xs filled
onward (page xs (ended j s)) rest = behind xs s (rest (suc j))

page-block : Blocks → Bool → Nat → Decisions → (n : Nat) → Keys n → Guards n → (Bits n → X) → Page X
page-block s true  k δ n ks gs g = page-of k (outcome (map g (s n δ ks gs)) exhausted)
page-block s false k δ n ks gs g = page-of k (outcome [] cut)

paged  : Blocks → Nat → Nat → Decisions → Plan X → Page X
pagedC : Blocks → Maybe Bool → Nat → Nat → Decisions → ID → Plan X → Plan X → Page X
paged s zero    f δ p                 = page [] filled
paged s (suc k) f δ (block n ks gs g) = page-block s (enough (need n δ ks) f) (suc k) δ n ks gs g
paged s (suc k) f δ (split i p q)     = pagedC s (decided i δ) (suc k) f δ i p q
pagedC s (just false) k f       δ i p q = paged s k f δ p
pagedC s (just true)  k f       δ i p q = paged s k f δ q
pagedC s nothing      k zero    δ i p q = page-of k (outcome [] cut)
pagedC s nothing      k (suc f) δ i p q = onward (paged s k f ((i , false) ∷ δ) p) λ j → paged s j f ((i , true) ∷ δ) q

------------------------------------------------------------------------
-- The page of a join

cons : X → Page X → Page X
cons x (page xs s) = page (x ∷ xs) s

private
  onward-cons : (x : X) (P : Page X) (r : Nat → Page X) → onward (cons x P) r ≡ cons x (onward P r)
  onward-cons x (page xs filled)      r = refl
  onward-cons x (page xs (ended j s)) r = refl

  worse-stop : (j : Nat) (s t : Status) → stop-at j (both s t) ≡ worse s (stop-at j t)
  worse-stop zero    s t = refl
  worse-stop (suc j) s t = refl

  onward-same : (P : Page X) {r r′ : Nat → Page X} → ((j : Nat) → r j ≡ r′ j) → onward P r ≡ onward P r′
  onward-same (page xs filled)      e = refl
  onward-same (page xs (ended j s)) e = cong (behind xs s) (e (suc j))

page-join : (k : Nat) (o q : Outcome X) → page-of k (join o q) ≡ onward (page-of k o) λ j → page-of j q
page-join k (outcome xs s) (outcome ys t) = go k xs
  where
  go : (k : Nat) (xs : List _) → page-of k (outcome (xs ++ ys) (both s t)) ≡ onward (page-of k (outcome xs s)) λ j → page-of j (outcome ys t)
  go zero    xs       = refl
  go (suc k) []       = cong (page (few (suc k) ys)) (worse-stop (room (suc k) ys) s t)
  go (suc k) (x ∷ xs) = trans (cong (cons x) (go k xs)) (sym (onward-cons x (page-of k (outcome xs s)) _))

------------------------------------------------------------------------
-- The theorem: the page is the page of the whole result, for any solver, plan, quota, fuel and
-- earlier decisions. Repeated values and the solver's order stay as they are.

paged-shared  : (s : Blocks) (p : Plan X) (k f : Nat) (δ : Decisions) → paged s k f δ p ≡ page-of k (shared s f δ p)
paged-sharedC : (s : Blocks) (m : Maybe Bool) (k f : Nat) (δ : Decisions) (i : ID) (p q : Plan X) → pagedC s m k f δ i p q ≡ page-of k (sharedC s m f δ i p q)
paged-shared s p                 zero    f δ = refl
paged-shared s (block n ks gs g) (suc k) f δ = at (enough (need n δ ks) f)
  where
  at : (c : Bool) → page-block s c (suc k) δ n ks gs g ≡ page-of (suc k) (at-block s c δ n ks gs g)
  at true  = refl
  at false = refl
paged-shared s (split i p q)     (suc k) f δ = paged-sharedC s (decided i δ) (suc k) f δ i p q
paged-sharedC s (just false) k f       δ i p q = paged-shared s p k f δ
paged-sharedC s (just true)  k f       δ i p q = paged-shared s q k f δ
paged-sharedC s nothing      k zero    δ i p q = refl
paged-sharedC s nothing      k (suc f) δ i p q = trans (cong (λ P → onward P _) (paged-shared s p k f _))
  (trans (onward-same (page-of k (shared s f _ p)) (λ j → paged-shared s q j f _)) (sym (page-join k (shared s f _ p) (shared s f _ q))))

module _ (s : Blocks) (listed : Listed s) where

  paged-search : (p : Plan X) (k f : Nat) (δ : Decisions) → paged s k f δ p ≡ page-of k (search f δ (tree p))
  paged-search p k f δ = trans (paged-shared s p k f δ) (cong (page-of k) (shared-search s listed p f δ))

  -- The answers alone
  front-is : (p : Plan X) (k f : Nat) (δ : Decisions) → front (paged s k f δ p) ≡ few k (answers (search f δ (tree p)))
  front-is p k f δ = cong front (paged-search p k f δ)

------------------------------------------------------------------------
-- What each reason to stop allows a client to say

private
  all-of : (k j : Nat) (t : Status) (o : Outcome X) → stop (page-of k o) ≡ ended j t → (page-of k o ≡ page (answers o) (ended j t)) × (status o ≡ t)
  all-of k j t (outcome xs s) = go k xs
    where
    told : Stop → Status
    told filled      = t
    told (ended _ s) = s
    ends : (r : Nat) → stop-at r s ≡ ended j t → s ≡ t
    ends (suc r) e = cong told e
    go : (k : Nat) (xs : List _) → stop-at (room k xs) s ≡ ended j t → (page-of k (outcome xs s) ≡ page xs (ended j t)) × (s ≡ t)
    go zero    xs       ()
    go (suc k) []       e = cong (page []) e , ends (suc k) e
    go (suc k) (x ∷ xs) e = let a , b = go k xs e in cong (cons x) a , b

  length : List X → Nat
  length []       = 0
  length (_ ∷ xs) = suc (length xs)

  full-front : (k : Nat) (o : Outcome X) → stop (page-of k o) ≡ filled → length (front (page-of k o)) ≡ k
  full-front k (outcome xs s) = go k xs
    where
    go : (k : Nat) (xs : List _) → stop-at (room k xs) s ≡ filled → length (few k xs) ≡ k
    go zero    xs       e = refl
    go (suc k) []       ()
    go (suc k) (x ∷ xs) e = cong suc (go k xs e)

module _ (s : Blocks) (listed : Listed s) (p : Plan X) (k f : Nat) (δ : Decisions) where

  private o = search f δ (tree p)

  -- `ended`: these are all answers that the search finds, and its status is the one given.
  ended-says : (j : Nat) (t : Status) → stop (paged s k f δ p) ≡ ended j t → (front (paged s k f δ p) ≡ answers o) × (status o ≡ t)
  ended-says j t e = let a , b = all-of k j t o (trans (sym (cong stop (paged-search s listed p k f δ))) e) in
    trans (front-is s listed p k f δ) (cong front a) , b

  -- Only `ended` with `exhausted` allows a claim about every answer of the program: one position
  -- in the page for each way to the value.
  complete : (j : Nat) → stop (paged s k f δ p) ≡ ended j exhausted → {v : X} → (v ∈ front (paged s k f δ p)) ≅ Derivation δ (tree p) v
  complete j e {v} = let a , b = ended-says j exhausted e in
    subst (λ xs → v ∈ xs ≅ Derivation δ (tree p) v) (sym a) (exact f δ (tree p) (subst Exhausted (sym b) tt))

  -- `filled`: there are as many as were asked for.
  filled-says : stop (paged s k f δ p) ≡ filled → length (front (paged s k f δ p)) ≡ k
  filled-says e = subst (λ P → length (front P) ≡ k) (sym (paged-search s listed p k f δ))
    (full-front k o (trans (sym (cong stop (paged-search s listed p k f δ))) e))

  -- Every answer on a page is one, whatever the reason.
  sound-page : {v : X} → v ∈ front (paged s k f δ p) → Derivation δ (tree p) v
  sound-page {v} m = sound f δ (tree p) (in-few k (answers o) (subst (v ∈_) (front-is s listed p k f δ) m))
    where
    in-few : (k : Nat) (xs : List X) → v ∈ few k xs → v ∈ xs
    in-few (suc k) (x ∷ xs) (inl e) = inl e
    in-few (suc k) (x ∷ xs) (inr m) = inr (in-few k xs m)
