{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12I, the steps and the cells of the three ways, counted in the definitions of
-- CA10D.Trie and CA12I.Descent, all evaluated in full. A lazy program does no more, and
-- may do less: what it does is measured (agda/ca12i).
module CA12I.Count where

open import Kics.Base
open import Kics.Bag using (trans; cong; subst)
open import Kics.Lift using (length)
open import Kics.Runtime
open import Search.Programs using (up-to; tree)
open import Agda.Builtin.Nat using (_-_)
open import CA10D.Trie
open import CA10D.Workloads using (visits)
import CA10F.Workload as W
open import CA12I.Descent

-- `descend` and `at` see the same nodes and leaves, and each makes one call for each.
-- `cells` counts the path, `makes` the nodes of one state that is made from it.
cells : {V : Set} → Path V → Nat
cells (here _ _)     = 1
cells (beyond _)     = 1
cells (under0 _ p _) = suc (cells p)
cells (under1 _ _ p) = suc (cells p)

makes : {V : Set} → Path V → Nat
makes (here _ _)     = 1
makes (beyond i)     = suc (length i)
makes (under0 _ p _) = suc (makes p)
makes (under1 _ _ p) = suc (makes p)

-- Of these nodes, those that stand where the parent has one. `twins` makes them on the
-- way back from the lookup, so it doesn't go down to them again.
replaced : {V : Set} → Path V → Nat
replaced (here _ _)     = 1
replaced (beyond _)     = 0
replaced (under0 _ p _) = suc (replaced p)
replaced (under1 _ _ p) = suc (replaced p)

added : {V : Set} → Path V → Nat
added (here _ _)     = 0
added (beyond i)     = suc (length i)
added (under0 _ p _) = added p
added (under1 _ _ p) = added p

-- After a miss: one cell for each node and leaf that the lookup saw, and as many new
-- nodes as `put` makes, which goes down the whole key.
Counted : {V : Set} → List Bool → Trie V → Descent V → Set
Counted i t (found _) = ⊤
Counted i t (open′ p) = (cells p ≡ visits t i) × (makes p ≡ suc (length i))

private
  one-more0 : {V : Set} (i : List Bool) (m : Maybe V) (l r : Trie V) (d : Descent V)
            → Counted i l d → Counted (false ∷ i) (node m l r) (on0 m r d)
  one-more0 i m l r (found _) _       = tt
  one-more0 i m l r (open′ _) (c , k) = cong suc c , cong suc k

  one-more1 : {V : Set} (i : List Bool) (m : Maybe V) (l r : Trie V) (d : Descent V)
            → Counted i r d → Counted (true ∷ i) (node m l r) (on1 m l d)
  one-more1 i m l r (found _) _       = tt
  one-more1 i m l r (open′ _) (c , k) = cong suc c , cong suc k

counted : {V : Set} (i : List Bool) (t : Trie V) → Counted i t (descend i t)
counted []          leaf                = refl , refl
counted (_ ∷ _)     leaf                = refl , refl
counted []          (node (just _) _ _) = tt
counted []          (node nothing _ _)  = refl , refl
counted (false ∷ i) (node m l r)        = one-more0 i m l r (descend i l) (counted i l)
counted (true ∷ i)  (node m l r)        = one-more1 i m l r (descend i r) (counted i r)

-- What it takes to make a state: `put` calls itself once for each node that it makes.
-- `fill` does too, and where the trie had ended it is called once more, to go on with
-- `put`. So a path never saves a call. What it saves is reading the key again, and what
-- it costs is its cells.
filling : {V : Set} → Path V → Nat
filling (here _ _)     = 1
filling (beyond i)     = suc (suc (length i))
filling (under0 _ p _) = suc (filling p)
filling (under1 _ _ p) = suc (filling p)

ended : {V : Set} → Path V → Nat
ended (here _ _)     = 0
ended (beyond _)     = 1
ended (under0 _ p _) = ended p
ended (under1 _ _ p) = ended p

no-call-saved : {V : Set} (i : List Bool) (t : Trie V) {p : Path V} → descend i t ≡ open′ p → filling p ≡ ended p + suc (length i)
no-call-saved i t {p} e = trans (as-made p) (cong (ended p +_) (snd (subst (Counted i t) e (counted i t))))
  where
  step : (a b : Nat) → suc (a + b) ≡ a + suc b
  step zero    b = refl
  step (suc a) b = cong suc (step a b)
  as-made : ∀ p → filling p ≡ ended p + makes p
  as-made (here _ _)     = refl
  as-made (beyond _)     = refl
  as-made (under0 _ p _) = trans (cong suc (as-made p)) (step (ended p) (makes p))
  as-made (under1 _ _ p) = trans (cong suc (as-made p)) (step (ended p) (makes p))

-- `twins` makes only the added nodes by further calls: the others are ready when the
-- lookup is back. That saves `replaced p` calls for each state that is looked at.
made-of-two : {V : Set} (p : Path V) → makes p ≡ replaced p + added p
made-of-two (here _ _)     = refl
made-of-two (beyond _)     = refl
made-of-two (under0 _ p _) = cong suc (made-of-two p)
made-of-two (under1 _ _ p) = cong suc (made-of-two p)

------------------------------------------------------------------------
-- Along a search

record Tally : Set where
  constructor tally
  field
    choices : Nat     -- lookups
    splits  : Nat     -- open choices that the fuel pays for: two states each
    visited : Nat     -- nodes and leaves seen by the lookups
    built   : Nat     -- nodes of all new states
    redone  : Nat     -- of these, how many replace one of the parent's
    kept    : Nat     -- cells of all paths, those at a cut included
    held    : Nat     -- most cells at one time that wait for a right side to begin
open Tally public

larger : Nat → Nat → Nat
larger zero    n       = n
larger (suc m) zero    = suc m
larger (suc m) (suc n) = suc (larger m n)

along  : {A : Set} → Nat → Trie Bool → Tree A → Tally
alongC : {A : Set} → Descent Bool → Nat → Trie Bool → Tree A → Tree A → Tally
alongS : Path Bool → Tally → Tally → Tally
seen   : Nat → Tally → Tally
along n t (ret _)        = tally 0 0 0 0 0 0 0
along n t fail           = tally 0 0 0 0 0 0 0
along n t (choice i l r) = seen (visits t i) (alongC (descend i t) n t l r)
seen v (tally c s w b d p h) = tally (suc c) s (v + w) b d p h
alongC (found false) n       t l r = along n t l
alongC (found true)  n       t l r = along n t r
alongC (open′ p)     zero    t l r = tally 0 0 0 0 0 (cells p) 0
alongC (open′ p)     (suc n) t l r = alongS p (along n (fill p false) l) (along n (fill p true) r)
alongS p (tally c s v b d q h) (tally c′ s′ v′ b′ d′ q′ h′) =
  tally (c + c′) (suc (s + s′)) (v + v′) (makes p + makes p + (b + b′)) (replaced p + replaced p + (d + d′))
        (cells p + (q + q′)) (larger (cells p + h) h′)

-- How often a key is followed from the root. A path is followed twice instead.
descents : Way → Tally → Nat
descents inserts c = choices c + (splits c + splits c)
descents path    c = choices c
descents at-once c = choices c

-- CA10D counted 81 visits and 180 nodes here.
chain-9 : along 9 leaf (tree (up-to 9)) ≡ tally 9 9 81 180 144 81 17
chain-9 = refl

shared-3 : along 4 leaf (W.tree W.full 3) ≡ tally 18 9 85 124 52 35 9
shared-3 = refl

-- Cut: the paths of the six choices that the fuel doesn't pay for are made and dropped.
shared-3-cut : along 2 leaf (W.tree W.full 3) ≡ tally 9 3 34 32 10 20 5
shared-3-cut = refl
