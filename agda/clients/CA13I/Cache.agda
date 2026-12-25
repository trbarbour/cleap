{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13I: a private cache for trees whose equal parts are written once. An entry
-- is found by its node, the fuel, and what the state answers on the node's keys. The
-- other decisions are forgotten. Every result comes with the proof that the search
-- without a cache gives the same, so a wrong hit isn't typeable.
module CA13I.Cache where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no; Discrete; _≟_; sym; trans; cong)
open import Kics.Runtime
open import CA13I.Keys

------------------------------------------------------------------------
-- A tree with sharing: a list of definitions, each of which refers only to later
-- ones. A node's identity is its place, and `tree` is what it stands for.

data Def (A : Set) : Set where
  leaf   : A → Def A
  none   : Def A
  branch : ID → Nat → Nat → Def A

Graph : Set → Set
Graph A = List (Def A)

tree   : {A : Set} → Graph A → Nat → Tree A
denote : {A : Set} → Def A → Graph A → Tree A
tree []      _       = fail
tree (d ∷ g) zero    = denote d g
tree (d ∷ g) (suc a) = tree g a
denote (leaf v)       g = ret v
denote none           g = fail
denote (branch i a b) g = choice i (tree g a) (tree g b)

------------------------------------------------------------------------
-- The table

Correct : {A : Set} → Tree A → Nat → Decisions → Set
Correct {A} t n δ = Σ (Outcome A) λ o → o ≡ search n δ t

record Entry {A : Set} (t : Tree A) (ks : List ID) : Set where
  constructor entry
  field
    fuel   : Nat
    seen   : List (Maybe Bool)
    result : Outcome A
    holds  : (δ : Decisions) → view ks δ ≡ seen → result ≡ search fuel δ t

record Cell {A : Set} (t : Tree A) : Set where
  constructor cell
  field
    support : List ID
    covers  : Covers support t
    entries : List (Entry t support)
open Cell

-- One cell for each node, at the same place as its definition
Cache : {A : Set} → Graph A → Set
Cache []      = ⊤
Cache (d ∷ g) = Cell (denote d g) × Cache g

support-at : {A : Set} (g : Graph A) → Cache g → (a : Nat) → Σ (List ID) λ ks → Covers ks (tree g a)
support-at []      c       a       = [] , λ _ → tt
support-at (d ∷ g) (x , c) zero    = support x , covers x
support-at (d ∷ g) (x , c) (suc a) = support-at g c a

-- The keys of each node are computed once, from those of its two parts, without repetition.
empty : {A : Set} (g : Graph A) → Cache g
empty []                   = tt
empty (leaf v ∷ g)         = cell [] (λ _ → tt) [] , empty g
empty (none ∷ g)           = cell [] (λ _ → tt) [] , empty g
empty (branch i a b ∷ g) = shareᴸ (empty g) λ c →
  cell (insert i (merge (fst (support-at g c a)) (fst (support-at g c b))))
       (covers-choice i (fst (support-at g c a)) (fst (support-at g c b)) (tree g a) (tree g b) (snd (support-at g c a)) (snd (support-at g c b))) [] , c

------------------------------------------------------------------------
-- Looking an entry up

private
  same-answer : Discrete (Maybe Bool)
  same-answer nothing      nothing      = yes refl
  same-answer nothing      (just _)     = no λ ()
  same-answer (just _)     nothing      = no λ ()
  same-answer (just false) (just false) = yes refl
  same-answer (just false) (just true)  = no λ ()
  same-answer (just true)  (just false) = no λ ()
  same-answer (just true)  (just true)  = yes refl

  both-same : {A : Set} {x y : A} {xs ys : List A} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  both-same refl refl = refl

  first-of : Maybe Bool → List (Maybe Bool) → Maybe Bool
  first-of m []      = m
  first-of _ (x ∷ _) = x
  others : List (Maybe Bool) → List (Maybe Bool)
  others []       = []
  others (_ ∷ xs) = xs

same-key : Discrete (List (Maybe Bool))
same-key []       []       = yes refl
same-key []       (_ ∷ _)  = no λ ()
same-key (_ ∷ _)  []       = no λ ()
same-key (x ∷ xs) (y ∷ ys) with same-answer x y | same-key xs ys
... | yes e | yes f = yes (both-same e f)
... | yes _ | no ¬f = no λ e → ¬f (cong others e)
... | no ¬e | _     = no λ e → ¬e (cong (first-of nothing) e)

find-entry : {A : Set} {t : Tree A} {ks : List ID} (n : Nat) (δ : Decisions) (key : List (Maybe Bool)) → view ks δ ≡ key
           → List (Entry t ks) → Maybe (Correct t n δ)
find-entry n δ key e []                             = nothing
find-entry n δ key e (entry m seen o holds ∷ es) with m ≟ n | same-key key seen
... | yes refl | yes f = just (o , holds δ (trans e f))
... | yes _    | no _  = find-entry n δ key e es
... | no _     | _     = find-entry n δ key e es

------------------------------------------------------------------------
-- The search with the cache, and what it does

record Tally : Set where
  constructor tally
  field
    hits misses : Nat
    lookups     : Nat         -- in the decisions: a node's keys at each request, and the choice's own key at a miss
    entries-met : Nat         -- entries in the node's cell at each request: at most this many are compared
open Tally public

count : {A : Set} → List A → Nat
count []       = 0
count (_ ∷ xs) = suc (count xs)

hit missed : Nat → Nat → Tally → Tally
hit    k e (tally h m l s) = tally (suc h) m (k + l) (e + s)
missed k e (tally h m l s) = tally h (suc m) (k + l) (e + s)

one-lookup : Tally → Tally
one-lookup (tally h m l s) = tally h m (suc l) s

record Reply {A : Set} (g : Graph A) (t : Tree A) (n : Nat) (δ : Decisions) : Set where
  constructor reply
  field
    found : Correct t n δ
    cache : Cache g
    spent : Tally
open Reply public

private
  joined : {A : Set} {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

-- `ask g c w a n δ`: the search of node `a` with fuel `n` from `δ`
ask     : {A : Set} (g : Graph A) → Cache g → Tally → (a n : Nat) (δ : Decisions) → Reply g (tree g a) n δ
compute : {A : Set} (d : Def A) (g : Graph A) → Cache g → Tally → (n : Nat) (δ : Decisions) → Reply g (denote d g) n δ
open-at : {A : Set} (m : Maybe Bool) (i : ID) (a b : Nat) (g : Graph A) → Cache g → Tally → (n : Nat) (δ : Decisions)
        → Σ (Σ (Outcome A) λ o → o ≡ searchC m n δ i (tree g a) (tree g b)) λ _ → Cache g × Tally

ask []      c       w a       n δ = reply (outcome [] exhausted , refl) c w
ask (d ∷ g) (x , c) w (suc a) n δ = shareᴸ (ask g c w a n δ) λ r → reply (found r) (x , cache r) (spent r)
ask {A} (d ∷ g) (x , c) w zero n δ = looked (view (support x) δ) refl
  where
  size = count (support x)
  met  = count (entries x)
  looked : (key : List (Maybe Bool)) → view (support x) δ ≡ key → Reply (d ∷ g) (denote d g) n δ
  looked key e = chosen (find-entry n δ key e (entries x))
    where
    store : Correct (denote d g) n δ → Cell (denote d g)
    store (o , p) = cell (support x) (covers x)
      (entry n key o (λ ε q → trans p (same-search n (denote d g) (covers x (same-view (support x) (trans e (sym q)))))) ∷ entries x)
    chosen : Maybe (Correct (denote d g) n δ) → Reply (d ∷ g) (denote d g) n δ
    chosen (just r) = reply r (x , c) (hit size met w)
    chosen nothing  = shareᴸ (compute d g c (missed size met w) n δ) λ r → reply (found r) (store (found r) , cache r) (spent r)

compute (leaf v)       g c w n δ = reply (outcome (v ∷ []) exhausted , refl) c w
compute none           g c w n δ = reply (outcome [] exhausted , refl) c w
compute (branch i a b) g c w n δ = shareᴸ (open-at (decided i δ) i a b g c (one-lookup w) n δ) λ r → reply (fst r) (fst (snd r)) (snd (snd r))

open-at (just false) i a b g c w n       δ = shareᴸ (ask g c w a n δ) λ r → found r , cache r , spent r
open-at (just true)  i a b g c w n       δ = shareᴸ (ask g c w b n δ) λ r → found r , cache r , spent r
open-at nothing      i a b g c w zero    δ = (outcome [] cut , refl) , c , w
open-at nothing      i a b g c w (suc n) δ =
  shareᴸ (ask g c w a n ((i , false) ∷ δ)) λ r → shareᴸ (ask g (cache r) (spent r) b n ((i , true) ∷ δ)) λ s →
  (join (fst (found r)) (fst (found s)) , joined (snd (found r)) (snd (found s))) , cache s , spent s

none-yet : Tally
none-yet = tally 0 0 0 0

cached : {A : Set} (g : Graph A) → Nat → Decisions → Outcome A
cached g n δ = fst (found (ask g (empty g) none-yet 0 n δ))

-- From any table that is well typed, so also from one filled by other requests
cached-search : {A : Set} (g : Graph A) (c : Cache g) (w : Tally) (a n : Nat) (δ : Decisions) → fst (found (ask g c w a n δ)) ≡ search n δ (tree g a)
cached-search g c w a n δ = snd (found (ask g c w a n δ))

work : {A : Set} (g : Graph A) → Nat → Decisions → Tally
work g n δ = spent (ask g (empty g) none-yet 0 n δ)

------------------------------------------------------------------------
-- The nodes that the search without a cache looks at, and its lookups in the decisions

record Plain : Set where
  constructor plain
  field
    looked-at asked : Nat

_⊕_ : Plain → Plain → Plain
plain a b ⊕ plain c d = plain (a + c) (b + d)

uncached  : {A : Set} → Nat → Decisions → Tree A → Plain
uncachedC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Plain
uncached n δ (ret _)        = plain 1 0
uncached n δ (choice i l r) = plain 1 1 ⊕ uncachedC (decided i δ) n δ i l r
uncached n δ fail           = plain 1 0
uncachedC (just false) n       δ i l r = uncached n δ l
uncachedC (just true)  n       δ i l r = uncached n δ r
uncachedC nothing      zero    δ i l r = plain 0 0
uncachedC nothing      (suc n) δ i l r = uncached n ((i , false) ∷ δ) l ⊕ uncached n ((i , true) ∷ δ) r

------------------------------------------------------------------------
-- What the keys cost before the first request: comparisons of two keys, and the
-- length of all the lists that are kept

scan : ID → List ID → Nat
scanB : Bool → ID → List ID → Nat
scan i []       = 0
scan i (k ∷ ks) = suc (scanB (sameID i k) i ks)
scanB true  i ks = 0
scanB false i ks = scan i ks

merging : List ID → List ID → Nat
merging []       js = 0
merging (k ∷ ks) js = scan k (merge ks js) + merging ks js

preparing : {A : Set} (g : Graph A) → Cache g → Nat × Nat
preparing []                 _       = 0 , 0
preparing (leaf _ ∷ g)       (_ , c) = preparing g c
preparing (none ∷ g)         (_ , c) = preparing g c
preparing (branch i a b ∷ g) (x , c) = shareᴸ (preparing g c) λ p → shareᴸ (merge (at a) (at b)) λ ks →
  scan i ks + merging (at a) (at b) + fst p , count (support x) + snd p
  where
  at : Nat → List ID
  at m = fst (support-at g c m)

prepared : {A : Set} (g : Graph A) → Nat × Nat
prepared g = preparing g (empty g)
