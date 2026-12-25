{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19B, the same account told by whole words. The word of a path is its route and then
-- its row. A word is there if it is consistent with what was decided before, and it costs one
-- unit for each different key in it that was open at the start (CA18D's `need`). The branches
-- that stopped are listed apart from the answers, and they alone decide the status.
module CA19B.Words where

open import Kics.Base
open import Kics.Bag using (_≅_ ; sym ; trans ; cong ; subst ; each)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths using (Fits ; FitsC ; same-bit≅ ; and≅)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA18D.Word
open import CA18D.Paths using (fits→ ; fits← ; consistent≅)
open import CA18D.Order using (consistent-models ; select-cong ; select-none)
open import CA19B.Told
open import CA19B.Plan
open import CA19B.Exact using (exact-plan)

private variable
  A : Set

------------------------------------------------------------------------
-- The word of a path

long : Route → Nat → Nat
long []      n = n
long (_ ∷ r) n = suc (long r n)

all-keys : (r : Route) {n : Nat} → Keys n → Keys (long r n)
all-keys []            ks = ks
all-keys ((i , _) ∷ r) ks = i , all-keys r ks

all-bits : (r : Route) {n : Nat} → Bits n → Bits (long r n)
all-bits []            ρ = ρ
all-bits ((_ , b) ∷ r) ρ = b , all-bits r ρ

------------------------------------------------------------------------
-- What `enter` finds on its way, said of the word

-- The word is consistent if the route can be entered and the row is consistent at its end.
at-end : Entry → (n : Nat) → Keys n → Bits n → Bool
at-end nothing        n ks ρ = false
at-end (just (_ , ε)) n ks ρ = consistent n ε ks ρ

-- `m` is the price of a branch that can be entered.
Price : Entry → (n : Nat) → Keys n → Nat → Set
Price nothing        n ks m = ⊤
Price (just (t , ε)) n ks m = t + need n ε ks ≡ m

private
  open _≅_

  bool-ext : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bool-ext true  b f g = sym (f refl)
  bool-ext false true  f g = g refl
  bool-ext false false f g = refl

  -- CA18D's test at the first position, in CA14C's form that adds decisions on the way
  at-first : Maybe Bool → (n : Nat) → Decisions → ID → Bool → Keys n → Bits n → Bool
  at-first (just c) n δ i b ks ρ = same-bit c b && consistent n δ ks ρ
  at-first nothing  n δ i b ks ρ = consistent n ((i , b) ∷ δ) ks ρ

  head : (n : Nat) (δ : Decisions) (i : ID) (b : Bool) (ks : Keys n) (ρ : Bits n) (m : Maybe Bool) → decided i δ ≡ m
       → consistent (suc n) δ (i , ks) (b , ρ) ≡ at-first m n δ i b ks ρ
  head n δ i b ks ρ m u = bool-ext _ _
    (λ e → there m (subst (λ m → FitsC m n δ i ks b ρ) u (fits← (suc n) δ (i , ks) (b , ρ) (to (consistent≅ (suc n) δ (i , ks) (b , ρ)) e))))
    (λ e → from (consistent≅ (suc n) δ (i , ks) (b , ρ)) (fits→ (suc n) δ (i , ks) (b , ρ) (subst (λ m → FitsC m n δ i ks b ρ) (sym u) (here m e))))
    where
    yes-test : (δ : Decisions) → Fits n δ ks ρ → consistent n δ ks ρ ≡ true
    yes-test δ p = from (consistent≅ n δ ks ρ) (fits→ n δ ks ρ p)
    yes-fits : (δ : Decisions) → consistent n δ ks ρ ≡ true → Fits n δ ks ρ
    yes-fits δ e = fits← n δ ks ρ (to (consistent≅ n δ ks ρ) e)
    there : (m : Maybe Bool) → FitsC m n δ i ks b ρ → at-first m n δ i b ks ρ ≡ true
    there (just c) (q , p) = to-and (from (same-bit≅ c b) q) (yes-test δ p)
      where
      to-and : {x y : Bool} → x ≡ true → y ≡ true → (x && y) ≡ true
      to-and refl e = e
    there nothing  p       = yes-test ((i , b) ∷ δ) p
    here : (m : Maybe Bool) → at-first m n δ i b ks ρ ≡ true → FitsC m n δ i ks b ρ
    here (just c) e = let q = to (and≅ (same-bit c b) _) e in to (same-bit≅ c b) (fst q) , yes-fits δ (snd q)
    here nothing  e = yes-fits ((i , b) ∷ δ) e

consistent-word : (r : Route) (δ : Decisions) (n : Nat) (ks : Keys n) (ρ : Bits n)
                → consistent (long r n) δ (all-keys r ks) (all-bits r ρ) ≡ at-end (enter δ r) n ks ρ

consistent-word []            δ n ks ρ = refl
consistent-word ((i , b) ∷ r) δ n ks ρ = trans (head (long r n) δ i b (all-keys r ks) (all-bits r ρ) (decided i δ) refl) (go (decided i δ))
  where
  if-same : (s : Bool) → (s && at-end (enter δ r) n ks ρ) ≡ at-end (only-if s (enter δ r)) n ks ρ
  if-same true  = refl
  if-same false = refl
  counted : (e : Entry) → at-end e n ks ρ ≡ at-end (one-more e) n ks ρ
  counted nothing  = refl
  counted (just _) = refl
  go : (m : Maybe Bool) → at-first m (long r n) δ i b (all-keys r ks) (all-bits r ρ) ≡ at-end (enterC m δ i b r) n ks ρ
  go (just c) = trans (cong (same-bit c b &&_) (consistent-word r δ n ks ρ)) (if-same (same-bit c b))
  go nothing  = trans (consistent-word r ((i , b) ∷ δ) n ks ρ) (counted (enter ((i , b) ∷ δ) r))

-- If the route can be entered, the price is that of the word: the keys, not the bits, make it.
price-word : (r : Route) (δ : Decisions) (n : Nat) (ks : Keys n) → Price (enter δ r) n ks (need (long r n) δ (all-keys r ks))
price-word []            δ n ks = refl
price-word ((i , b) ∷ r) δ n ks = go (decided i δ) refl
  where
  rest = all-keys r ks
  at : (e : Entry) {k m : Nat} → k ≡ m → Price e n ks k → Price e n ks m
  at e refl p = p
  cost-of : {m : Maybe Bool} → decided i δ ≡ m → length (open-keysC (known m) (long r n) (shut δ) i rest) ≡ need (suc (long r n)) δ (i , rest)
  cost-of u = sym (cong (λ m → length (open-keysC (known m) (long r n) (shut δ) i rest)) u)
  if-entered : (s : Bool) (e : Entry) {m : Nat} → Price e n ks m → Price (only-if s e) n ks m
  if-entered true  e p = p
  if-entered false e p = tt
  unit : (e : Entry) {m : Nat} → Price e n ks m → Price (one-more e) n ks (suc m)
  unit nothing  p = tt
  unit (just _) p = cong suc p
  go : (m : Maybe Bool) → decided i δ ≡ m → Price (enterC m δ i b r) n ks (need (suc (long r n)) δ (i , rest))
  go (just c) u = at (only-if (same-bit c b) (enter δ r)) (cost-of u) (if-entered (same-bit c b) (enter δ r) (price-word r δ n ks))
  go nothing  u = at (one-more (enter ((i , b) ∷ δ) r)) (cost-of u) (unit (enter ((i , b) ∷ δ) r)
    (at (enter ((i , b) ∷ δ) r) (cong length (open-keys-cong (long r n) _ _ (shut-more i b δ) rest)) (price-word r ((i , b) ∷ δ) n ks)))

------------------------------------------------------------------------
-- Answers and stopped branches, apart

affordable : Nat → Nat → Bool
affordable price f = by (≤-or-more price f)
  where
  by : (price ≤ f) ⊎ (suc f ≤ price) → Bool
  by (inl _) = true
  by (inr _) = false

if-list : Bool → List A → List A
if-list true  xs = xs
if-list false xs = []

word-price : Decisions → Branch A → Nat
word-price δ β = need (long (route β) (width β)) δ (all-keys (route β) (keys β))

open-route : Decisions → Branch A → Bool
open-route δ β = consistent (long (route β) 0) δ (all-keys (route β) tt) (all-bits (route β) tt)

-- The rows of a branch whose words are consistent and whose guards hold, in order
word-rows : Decisions → (β : Branch A) → List (Bits (width β))
word-rows δ β = select (λ ρ → consistent (long (route β) (width β)) δ (all-keys (route β) (keys β)) (all-bits (route β) ρ)) (models (width β) (guards β))

-- The branch goes on, and its price is more than the fuel. Its guards aren't looked at.
stops : Nat → Decisions → Branch A → Bool
stops f δ β = open-route δ β && flip (affordable (word-price δ β) f)

found : Nat → Decisions → Branch A → List A
found f δ β = if-list (affordable (word-price δ β) f) (map (result β) (word-rows δ β))

stopped : Nat → Decisions → Plan A → List (Branch A)
stopped f δ p = select (stops f δ) (branches p)

cut-if-any : List A → Status
cut-if-any []      = exhausted
cut-if-any (_ ∷ _) = cut

private
  stop-status : Bool → Status
  stop-status true  = cut
  stop-status false = exhausted

  same-outcome : {xs ys : List A} {s t : Status} → xs ≡ ys → s ≡ t → outcome xs s ≡ outcome ys t
  same-outcome refl refl = refl

  by-word : (f : Nat) (δ : Decisions) (β : Branch A) → observed f δ β ≡ outcome (found f δ β) (stop-status (stops f δ β))
  by-word {A} f δ β = go (enter δ (route β)) refl
    where
    r = route β
    n = width β
    nil : (b : Bool) → [] ≡ if-list {A} b []
    nil true  = refl
    nil false = refl
    settle : (price : Nat) (xs : List A) → paid price f xs ≡ outcome (if-list (affordable price f) xs) (stop-status (flip (affordable price f)))
    settle price xs with ≤-or-more price f
    ... | inl _ = refl
    ... | inr _ = refl
    rows-at : (e : Entry) → enter δ r ≡ e → word-rows δ β ≡ select (at-end e n (keys β)) (models n (guards β))
    rows-at e v = select-cong (λ ρ → trans (consistent-word r δ n (keys β) ρ) (cong (λ e → at-end e n (keys β) ρ) v)) (models n (guards β))
    route-at : (e : Entry) → enter δ r ≡ e → open-route δ β ≡ at-end e 0 tt tt
    route-at e v = trans (consistent-word r δ 0 tt tt) (cong (λ e → at-end e 0 tt tt) v)
    go : (e : Entry) → enter δ r ≡ e → entered e f n (keys β) (guards β) (result β) ≡ outcome (found f δ β) (stop-status (stops f δ β))
    go nothing        v rewrite route-at nothing v | rows-at nothing v | select-none (models n (guards β)) = same-outcome (nil _) refl
    go (just (t , ε)) v rewrite route-at (just (t , ε)) v | rows-at (just (t , ε)) v | subst (λ e → Price e n (keys β) (word-price δ β)) v (price-word r δ n (keys β)) | solved-models n ε (keys β) (guards β) = settle (word-price δ β) _

-- The search of a plan: the affordable words that are consistent and satisfy, in the order of
-- the branches, and a cut exactly if some branch stopped.
by-words : {A : Set} (p : Plan A) (f : Nat) (δ : Decisions)
         → search f δ (tree p) ≡ outcome (each (branches p) (found f δ)) (cut-if-any (stopped f δ p))
by-words {A} p f δ = trans (exact-plan p f δ) (go (branches p))
  where
  add : (b : Bool) (β : Branch A) (βs : List (Branch A)) → both (stop-status b) (cut-if-any βs) ≡ cut-if-any (keep-if b β βs)
  add true  β βs = refl
  add false β βs = refl
  go : (βs : List (Branch A)) → all-observed f δ βs ≡ outcome (each βs (found f δ)) (cut-if-any (select (stops f δ) βs))
  go []       = refl
  go (β ∷ βs) rewrite by-word f δ β | go βs = same-outcome refl (add (stops f δ β) β _)
