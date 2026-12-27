{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28N, the client with its work is CA25O's, its pairs are those of the landed search, and its
-- work before the first answer is bounded.
module CA28N.First where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; onto)
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Replay using (Trace ; trace ; made)
open import CA20L.Priced using (walk ; walkC ; walk-search ; gather ; joined)
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client ; with-way ; searching)
open import CA22J.Flow using (placed)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (settled ; clear ; distinct)
open import CA23R.Routes using (Check ; no-check ; one-check ; each-time ; over ; flat ; going-on ; going-on-gives)
open import CA23R.Serve
open import CA23R.Streams
open import CA25O.Client using (module Delayed ; unknown-right ; unknown-search)
open import CA25O.Delay
open import CA28N.Bound
open import CA28N.Client
open import CA28N.Later

private variable
  A B C : Set

private
  here-gives : Gives {A} {B} here-it-is spots
  here-gives m ε a b exhausted next = refl
  here-gives m ε a b cut       next = refl

------------------------------------------------------------------------
-- Its work before the first answer. No check and no record is in it.

module _ {A B C : Set} (go : Going A B C) (g : Paced A B C) where
  open Measured go g

  delay : (allow : Decisions → Bool) (n : Nat) (δ : Decisions) (t : Tree A) (u v : Tree B) → cost (delaying allow n δ t u v) ≡ asked g (pairs n δ t u)
  delay allow n δ t u v = trans (ask-cost (one-success δ u) _ (firsts n δ t) exhausted) (asked-flatten g (below δ u) (λ _ → at) (firsts n δ t) exhausted)

  delay-unknown : (c : Check) (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → cost (unknown c n δ t u) ≡ asked g (pairs n δ t u)
  delay-unknown no-check  n δ t u = delay (λ _ → false) n δ t u u
  delay-unknown one-check n δ t u = delay (λ _ → settled δ (trimmed n δ t) (trimmed n δ u)) n δ t u (trimmed n δ u)
  delay-unknown each-time n δ t u = delay (λ own → clear own (distinct (trimmed n δ u))) n δ t u (trimmed n δ u)

------------------------------------------------------------------------
-- It is CA25O's client.

private
  goes-spots  : {X : Set} (keep : Keep B X) (R : X → Outcome C) (n : Nat) (own ε : Decisions) (t : Tree B)
              → let o = walk (kept keep) n own ε t in goes R (answers o) (status o) ≡ walk (λ m o b → R (keep m o b)) n own ε t
  goes-spotsC : {X : Set} (d : Maybe Bool) (keep : Keep B X) (R : X → Outcome C) (n : Nat) (own ε : Decisions) (i : ID) (l r : Tree B)
              → let o = walkC (kept keep) d n own ε i l r in goes R (answers o) (status o) ≡ walkC (λ m o b → R (keep m o b)) d n own ε i l r
  goes-spots {X = X} keep R n own ε (ret b) = alone (R (keep n own b))
    where
    ++-[] : {Z : Set} (xs : List Z) → xs ++ [] ≡ xs
    ++-[] []       = refl
    ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)
    both-end : (p : Status) → both p exhausted ≡ p
    both-end exhausted = refl
    both-end cut       = refl
    outcomes : {Z : Set} {xs ys : List Z} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
    outcomes refl refl = refl
    alone : (o : Outcome _) → join o (outcome [] exhausted) ≡ o
    alone (outcome xs s) = outcomes (++-[] xs) (both-end s)
  goes-spots keep R n own ε (choice i l r) = goes-spotsC (decided i ε) keep R n own ε i l r
  goes-spots keep R n own ε fail           = refl
  goes-spotsC (just false) keep R n       own ε i l r = goes-spots keep R n own ε l
  goes-spotsC (just true)  keep R n       own ε i l r = goes-spots keep R n own ε r
  goes-spotsC nothing      keep R zero    own ε i l r = refl
  goes-spotsC nothing      keep R (suc n) own ε i l r = trans (goes-both R (answers L) (answers N) (status L) (status N)) (joined (goes-spots keep R n _ _ l) (goes-spots keep R n _ _ r))
    where
    L = walk (kept keep) n ((i , false) ∷ own) ((i , false) ∷ ε) l
    N = walk (kept keep) n ((i , true) ∷ own) ((i , true) ∷ ε) r

  -- Waiting without a limit for ways that all mean the same is each way in turn.
  waiting-each : {X : Set} (plain : Way X C) (R : X → Outcome C) → ((x : X) → Means (plain x) (R x)) → (xs : List X) (s p : Status)
               → waiting always plain plain (encode xs s) p ≡ placed (goes R xs s) p done
  waiting-each plain R e xs s p = waiting-means always plain plain R e xs s (means-all xs) p
    where
    means-all : (xs : List _) → All (λ x → Means (plain x) (R x)) xs
    means-all []       = tt
    means-all (x ∷ xs) = e x , means-all xs

  a-road : {X : Set} (keep : Keep B X) (n : Nat) (ε : Decisions) (t : Tree B)
         → let o = walk (kept keep) n [] ε t in strip (road keep n [] ε t exhausted end) ≡ encode (answers o) (status o)
  a-road keep n ε t = trans (road-means keep n [] ε t exhausted end) (placed-alone (walk (kept keep) n [] ε t))

module _ {A B C : Set} (go : Going A B C) (g : Paced A B C) (W : Client A B C) (gives : Gives go W)
         (paced : (s : Spot A B) → now (g s) ≡ flat (W (fuel s) (all s) (one s) (two s))) where
  open Measured go g
  open Engine go using (afresh ; either)

  private
    R : Decisions → Tree B → Trace A → Outcome C
    R δ u (trace a own m) = walk (λ l o b → W l (o ++ (own ++ δ)) a b) m [] (own ++ δ) u

    at-spot : Spot A B → Outcome C
    at-spot s = W (fuel s) (all s) (one s) (two s)

    at-means : (s : Spot A B) → Means (at s) (at-spot s)
    at-means s = gives (fuel s) (all s) (one s) (two s)

    success-means : (δ : Decisions) (u : Tree B) (x : Trace A) → now (one-success δ u x) ≡ flat (R δ u x)
    success-means δ u x@(trace a own m) = trans (ask-same g at at at-spot at-means paced (below δ u x) exhausted)
      (trans (cong (λ s → waiting always at at s exhausted) (a-road keep m (own ++ δ) u))
      (trans (waiting-each at at-spot at-means (answers o) (status o) exhausted)
      (trans (cong (λ q → placed q exhausted done) (goes-spots keep at-spot m [] (own ++ δ) u)) (placed-alone (R δ u x)))))
      where
      keep : Keep B (Spot A B)
      keep l o b = spot l (o ++ (own ++ δ)) a b
      o = walk (kept keep) m [] (own ++ δ) u

    afresh-means : (δ : Decisions) (u : Tree B) (x : Trace A) → Means (afresh δ u x) (R δ u x)
    afresh-means δ u (trace a own m) = through-means (own ++ δ) (λ l ε b → go l ε a b) (λ l o b → W l (o ++ (own ++ δ)) a b) (λ l o b → gives l (o ++ (own ++ δ)) a b) m [] u

    the-firsts : (n : Nat) (δ : Decisions) (t : Tree A) → strip (firsts n δ t) ≡ successes n [] δ t exhausted done
    the-firsts n δ t = trans (road-means _ n [] δ t exhausted end) (sym (successes-mean n [] δ t exhausted done))

  -- For every permission, trees, fuel and decisions, without a premise about the permission
  delaying-same : (allow : Decisions → Bool) (n : Nat) (δ : Decisions) (t : Tree A) (u v : Tree B) → now (delaying allow n δ t u v) ≡ Delayed.delaying go always allow n δ t u v
  delaying-same allow n δ t u v = trans (ask-same (one-success δ u) (afresh δ u) others (R δ u) (afresh-means δ u) (success-means δ u) (firsts n δ t) exhausted)
    (cong (λ s → waiting always (afresh δ u) others s exhausted) (the-firsts n δ t))
    where others = λ x → either (allow (made x)) δ u (gather with-way n 0 [] δ v) x

  unknown-same : (c : Check) (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → now (unknown c n δ t u) ≡ Delayed.unknown go always c n δ t u
  unknown-same no-check  n δ t u = delaying-same (λ _ → false) n δ t u u
  unknown-same one-check n δ t u = delaying-same (λ _ → settled δ (trimmed n δ t) (trimmed n δ u)) n δ t u (trimmed n δ u)
  unknown-same each-time n δ t u = delaying-same (λ own → clear own (distinct (trimmed n δ u))) n δ t u (trimmed n δ u)

------------------------------------------------------------------------
-- The pairs are those of the landed search, each with its decisions and fuel.

pairs-are : (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → strip (pairs n δ t u) ≡ flat (over spots n δ (pair t u))
pairs-are {A} {B} n δ t u = trans (strip-flatten (below δ u) (firsts n δ t) exhausted)
  (trans (each-same (strip (firsts n δ t)) exhausted)
  (trans (cong (λ s → each (afresh δ u) s exhausted) (trans (road-means _ n [] δ t exhausted end) (sym (successes-mean n [] δ t exhausted done))))
  (trans (sym (at-once (successes n [] δ t exhausted done))) (unknown-right here-it-is spots here-gives (only zero) no-check t u n δ))))
  where
  open Engine {A} {B} here-it-is using (afresh)
  same : (x : Trace A) (p : Status) (next : Status → Stream (Spot A B)) → onto p (strip (below δ u x)) next ≡ afresh δ u x p next
  same (trace a own m) p next = trans (cong (λ s → onto p s next) (a-road (λ l o b → spot l (o ++ (own ++ δ)) a b) m (own ++ δ) u))
    (sym (through-means (own ++ δ) (λ l ε b → here-it-is l ε a b) (λ l o b → spots l (o ++ (own ++ δ)) a b) (λ l o b → here-gives l (o ++ (own ++ δ)) a b) m [] u p next))
  roads : Way (Trace A) (Spot A B)
  roads x p next = onto p (strip (below δ u x)) next
  each-same : (s : Stream (Trace A)) (p : Status) → each roads s p ≡ each (afresh δ u) s p
  each-same (done q)    p = refl
  each-same (yield x s) p = trans (next-same p (strip (below δ u x)) (λ q → each-same s q)) (same x p (λ q → each (afresh δ u) s q))
  at-once : (s : Stream (Trace A)) → waiting (only zero) (afresh δ u) (afresh δ u) s exhausted ≡ each (afresh δ u) s exhausted
  at-once (done q)    = refl
  at-once (yield x s) = refl

------------------------------------------------------------------------
-- The bound: the search for the first k + 1 pairs, the price of k refused ones and that of one
-- answer. `k` is a statement about the pairs of the landed search.

module _ {A B C : Set} (go : Going A B C) (g : Paced A B C) (w a : Nat) (modest : (s : Spot A B) → Modest w a (g s)) where
  open Measured go g

  first-answer-bound : (c : Check) (k n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → Few g k (flat (over spots n δ (pair t u)))
                     → cost (unknown c n δ t u) ≤ upstream k (pairs n δ t u) + (k * w + a)
  first-answer-bound c k n δ t u few = subst (_≤ upstream k (pairs n δ t u) + (k * w + a)) (sym (delay-unknown go g c n δ t u))
    (asked-bounded g w a modest k (pairs n δ t u) (subst (Few g k) (sym (pairs-are n δ t u)) few))

  -- The search for the pairs is bounded by the size of the trees, whatever the fuel.
  upstream-bound : (k n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → upstream k (pairs n δ t u) ≤ nodes t + leaves t * nodes u
  upstream-bound k n δ t u = then-≤ (upstream k (pairs n δ t u)) (steps (pairs n δ t u)) (nodes t + leaves t * nodes u) (upstream-steps k (pairs n δ t u))
    (then-≤ (steps (pairs n δ t u)) (steps (firsts n δ t) + found (firsts n δ t) * nodes u) (nodes t + leaves t * nodes u)
      (flatten-steps (below δ u) (nodes u) (λ x → road-steps _ (Trace.spare x) [] (made x ++ δ) u) (firsts n δ t) exhausted)
      (sum-≤ (steps (firsts n δ t)) (nodes t) (found (firsts n δ t) * nodes u) (leaves t * nodes u) (road-steps _ n [] δ t)
        (product-≤ (found (firsts n δ t)) (leaves t) (nodes u) (nodes u) (road-found _ n [] δ t) (≤-refl (nodes u)))))

  sized-bound : (c : Check) (k n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → Few g k (flat (over spots n δ (pair t u)))
              → cost (unknown c n δ t u) ≤ (nodes t + leaves t * nodes u) + (k * w + a)
  sized-bound c k n δ t u few = then-≤ (cost (unknown c n δ t u)) (upstream k (pairs n δ t u) + (k * w + a)) ((nodes t + leaves t * nodes u) + (k * w + a))
    (first-answer-bound c k n δ t u few)
    (sum-≤ (upstream k (pairs n δ t u)) (nodes t + leaves t * nodes u) (k * w + a) (k * w + a) (upstream-bound k n δ t u) (≤-refl (k * w + a)))

------------------------------------------------------------------------
-- A client that searches a further tree at each pair

looking-paced : (more : A × B → Tree C) (s : Spot A B) → now (looking more s) ≡ flat (searching more (fuel s) (all s) (one s) (two s))
looking-paced more s = trans (now-first (road _ (fuel s) [] (all s) (more (one s , two s)) exhausted end))
  (trans (a-road (λ _ _ c → c) (fuel s) (all s) (more (one s , two s))) (cong flat (walk-search (fuel s) [] (all s) (more (one s , two s)))))

looking-cost : (more : A × B → Tree C) (s : Spot A B) → cost (looking more s) ≤ nodes (more (one s , two s))
looking-cost more s = then-≤ (cost (first r)) (steps r) (nodes (more (one s , two s))) (first-cost r) (road-steps (λ _ _ c → c) (fuel s) [] (all s) (more (one s , two s)))
  where r = road (λ _ _ c → c) (fuel s) [] (all s) (more (one s , two s)) exhausted end

-- The class: a tree of no more than w nodes at each pair
Small : Nat → (A × B → Tree C) → Set
Small w more = (x : _) → nodes (more x) ≤ w

small-modest : (w : Nat) (more : A × B → Tree C) → Small w more → (s : Spot A B) → Modest w w (looking more s)
small-modest w more small s = by (replies (looking more s)) (then-≤ (cost (looking more s)) (nodes (more (one s , two s))) w (looking-cost more s) (small (one s , two s)))
  where
  by : (b : Bool) → cost (looking more s) ≤ w → Costs w w b (cost (looking more s))
  by true  p = p
  by false p = p

-- Tests are members.
testing-small : (f : A × B → Bool) → Small 1 (testing f)
testing-small f x = by (f x)
  where
  by : (b : Bool) → nodes (Testing.by f x b) ≤ 1
  by true  = tt
  by false = tt

-- A test refuses exactly the pairs on which it says no.
testing-replies : (f : A × B → Bool) (s : Spot A B) → replies (looking (testing f) s) ≡ f (one s , two s)
testing-replies f s = by (f (one s , two s))
  where
  by : (b : Bool) → begins (now (first (road (λ _ _ c → c) (fuel s) [] (all s) (Testing.by f (one s , two s) b) exhausted end))) ≡ b
  by true  = refl
  by false = refl

------------------------------------------------------------------------
-- Together, for a small continuation: the stream is the search of the whole program, and its work
-- before the first answer is bounded.

module _ (more : A × B → Tree C) where
  open Measured (going-on more) (looking more)

  search-measured : (c : Check) (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → now (unknown c n δ t u) ≡ flat (search n δ (pair t u >>=ᵀ more))
  search-measured c n δ t u = trans (unknown-same (going-on more) (looking more) (searching more) (going-on-gives more) (looking-paced more) c n δ t u)
    (unknown-search always n δ t u c more)

  small-bound : (w : Nat) → Small w more → (c : Check) (k n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → Few (looking more) k (flat (over spots n δ (pair t u)))
              → cost (unknown c n δ t u) ≤ upstream k (pairs n δ t u) + (k * w + w)
  small-bound w small = first-answer-bound (going-on more) (looking more) w w (small-modest w more small)
