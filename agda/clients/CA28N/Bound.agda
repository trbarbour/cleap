{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28N, what is true of counted streams and roads: they are the landed searches, and the
-- work before the first answer has a bound with three parts.
module CA28N.Bound where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; onto)
open import CA13A.Stream using (Stream ; yield ; done)
open import CA20L.Priced using (Worker ; walk ; walkC ; one ; joined)
open import CA22J.Flow using (Next ; placed)
open import CA23R.Streams
open import CA25O.Delay using (Way ; always ; waiting ; until)
open import CA28N.Later

private variable
  A C X Y : Set

------------------------------------------------------------------------
-- A road without its steps is the landed search.

kept : Keep A X → Worker A X
kept keep n own a = one (keep n own a)

private
  both-cut : (p : Status) → both p cut ≡ cut
  both-cut exhausted = refl
  both-cut cut       = refl
  both-end : (p : Status) → both p exhausted ≡ p
  both-end exhausted = refl
  both-end cut       = refl

road-means  : (keep : Keep A X) (n : Nat) (own ε : Decisions) (t : Tree A) (p : Status) (next : Status → Road X)
            → strip (road keep n own ε t p next) ≡ placed (walk (kept keep) n own ε t) p (λ q → strip (next q))
road-meansC : (d : Maybe Bool) (keep : Keep A X) (n : Nat) (own ε : Decisions) (i : ID) (l r : Tree A) (p : Status) (next : Status → Road X)
            → strip (roadC keep d n own ε i l r p next) ≡ placed (walkC (kept keep) d n own ε i l r) p (λ q → strip (next q))
road-means keep n own ε (ret a)        p next = cong (λ q → yield (keep n own a) (strip (next q))) (sym (both-end p))
road-means keep n own ε (choice i l r) p next = road-meansC (decided i ε) keep n own ε i l r p next
road-means keep n own ε fail           p next = cong (λ q → strip (next q)) (sym (both-end p))
road-meansC (just false) keep n       own ε i l r p next = road-means keep n own ε l p next
road-meansC (just true)  keep n       own ε i l r p next = road-means keep n own ε r p next
road-meansC nothing      keep zero    own ε i l r p next = cong (λ q → strip (next q)) (sym (both-cut p))
road-meansC nothing      keep (suc n) own ε i l r p next = trans (road-means keep n _ _ l p _)
  (trans (next-same p (encode (answers L) (status L)) (λ q → road-means keep n _ _ r q next)) (sym (placed-join L R p (λ q → strip (next q)))))
  where
  L = walk (kept keep) n ((i , false) ∷ own) ((i , false) ∷ ε) l
  R = walk (kept keep) n ((i , true) ∷ own) ((i , true) ∷ ε) r

------------------------------------------------------------------------
-- A client that is asked along a road

private
  onto-end : (p s : Status) (cs : List C) (f : Next C) → onto exhausted (onto p (encode cs s) done) f ≡ onto p (encode cs s) f
  onto-end p s []       f = refl
  onto-end p s (c ∷ cs) f = cong (yield c) (onto-end p s cs f)

  now-served : (f : X → Later C) (others : Way X C) (r : Road X) (p : Status) (l : Later C) → now (served f others r p l) ≡ now (taken f others r p (now l))
  now-served f others r p (work l)  = now-served f others r p l
  now-served f others r p (ready s) = refl

-- It is CA25O's client that waits without a limit, whatever the other way does.
module _ (f : X → Later C) (plain others : Way X C) (R : X → Outcome C)
         (plain-means : (x : X) → Means (plain x) (R x)) (f-means : (x : X) → now (f x) ≡ encode (answers (R x)) (status (R x))) where

  ask-same   : (r : Road X) (p : Status) → now (ask f others r p) ≡ waiting always plain others (strip r) p
  taken-same : (r : Road X) (p : Status) (o : Outcome C) → now (taken f others r p (encode (answers o) (status o))) ≡ until always plain others (strip r) (placed o p done)
  ask-same (end s)    p = refl
  ask-same (step r)   p = ask-same r p
  ask-same (here x r) p = trans (now-served f others r p (f x)) (trans (cong (λ s → now (taken f others r p s)) (f-means x))
    (trans (taken-same r p (R x)) (cong (until always plain others (strip r)) (sym (plain-means x p done)))))
  taken-same r p (outcome []       q) = ask-same r (both p q)
  taken-same r p (outcome (c ∷ cs) q) = cong (yield c) (sym (onto-end p q cs _))

------------------------------------------------------------------------
-- Its work before the first answer: the nodes of the road up to there, and the client's own at
-- each success that it was asked at

asked : (X → Later C) → Road X → Nat
asked f (end s)    = zero
asked f (step r)   = suc (asked f r)
asked f (here x r) = cost (f x) + unless (replies (f x)) (asked f r)

replied : (X → Later C) → Road X → Bool
replied f (end s)    = false
replied f (step r)   = replied f r
replied f (here x r) = replies (f x) || replied f r

ask-cost    : (f : X → Later C) (others : Way X C) (r : Road X) (p : Status) → cost (ask f others r p) ≡ asked f r
served-cost : (f : X → Later C) (others : Way X C) (r : Road X) (p : Status) (l : Later C) → cost (served f others r p l) ≡ cost l + unless (replies l) (asked f r)
ask-cost f others (end s)    p = refl
ask-cost f others (step r)   p = cong suc (ask-cost f others r p)
ask-cost f others (here x r) p = served-cost f others r p (f x)
served-cost f others r p (work l)            = cong suc (served-cost f others r p l)
served-cost f others r p (ready (yield c s)) = refl
served-cost f others r p (ready (done q))    = ask-cost f others r (both p q)

ask-replies    : (f : X → Later C) (others : Way X C) (r : Road X) (p : Status) → replies (ask f others r p) ≡ replied f r
served-replies : (f : X → Later C) (others : Way X C) (r : Road X) (p : Status) (l : Later C) → replies (served f others r p l) ≡ replies l || replied f r
ask-replies f others (end s)    p = refl
ask-replies f others (step r)   p = ask-replies f others r p
ask-replies f others (here x r) p = served-replies f others r p (f x)
served-replies f others r p (work l)            = served-replies f others r p l
served-replies f others r p (ready (yield c s)) = refl
served-replies f others r p (ready (done q))    = ask-replies f others r (both p q)

------------------------------------------------------------------------
-- A road below each success of another one

private
  strip-append : (r : Road X) (f : Status → Road X) → strip (append r f) ≡ onto exhausted (strip r) (λ q → strip (f q))
  strip-append (end s)    f = refl
  strip-append (step r)   f = strip-append r f
  strip-append (here x r) f = cong (yield x) (strip-append r f)

  onto-later : (p : Status) (s : Stream C) (f : Next C) → onto p s f ≡ onto exhausted s (λ q → f (both p q))
  onto-later p (yield c s) f = cong (yield c) (onto-later p s f)
  onto-later p (done q)    f = refl

strip-flatten : (K : X → Road Y) (r : Road X) (p : Status) → strip (flatten K r p) ≡ each (λ x p next → onto p (strip (K x)) next) (strip r) p
strip-flatten K (end s)    p = refl
strip-flatten K (step r)   p = strip-flatten K r p
strip-flatten K (here x r) p = trans (strip-append (K x) _) (trans (next-same exhausted (strip (K x)) (λ q → strip-flatten K r (both p q))) (sym (onto-later p (strip (K x)) _)))

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-zero : (a : Nat) → a + zero ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  after-both : (b b′ : Bool) (c m n : Nat) → c + unless b (m + unless b′ n) ≡ (c + unless b m) + unless (b || b′) n
  after-both true  b′ c m n = sym (+-zero (c + zero))
  after-both false b′ c m n = sym (+-assoc c m (unless b′ n))

  asked-append : (g : X → Later C) (r : Road X) (f : Status → Road X) (n : Nat) → ((q : Status) → asked g (f q) ≡ n) → asked g (append r f) ≡ asked g r + unless (replied g r) n
  asked-append g (end s)    f n e = e s
  asked-append g (step r)   f n e = cong suc (asked-append g r f n e)
  asked-append g (here x r) f n e = trans (cong (λ m → cost (g x) + unless (replies (g x)) m) (asked-append g r f n e))
    (after-both (replies (g x)) (replied g r) (cost (g x)) (asked g r) n)

-- Two clients inside each other have the work of one client on the flat road.
asked-flatten : (g : Y → Later C) (K : X → Road Y) (others : X → Way Y C) (r : Road X) (p : Status)
              → asked (λ x → ask g (others x) (K x) exhausted) r ≡ asked g (flatten K r p)
asked-flatten g K others (end s)    p = refl
asked-flatten g K others (step r)   p = cong suc (asked-flatten g K others r p)
asked-flatten g K others (here x r) p = trans (two (ask-cost g (others x) (K x) exhausted) (ask-replies g (others x) (K x) exhausted))
  (sym (asked-append g (K x) _ _ (λ q → sym (asked-flatten g K others r (both p q)))))
  where
  two : {c d m : Nat} {a b : Bool} → c ≡ d → a ≡ b → c + unless a m ≡ d + unless b m
  two refl refl = refl

------------------------------------------------------------------------
-- The bound

-- A client that finds no answer at a success knows it after `w`, and has its first answer after `a`.
Costs : Nat → Nat → Bool → Nat → Set
Costs w a true  c = c ≤ a
Costs w a false c = c ≤ w

Modest : Nat → Nat → Later C → Set
Modest w a l = Costs w a (replies l) (cost l)

-- At most k successes are refused before one is answered, or before the end. It speaks of the
-- successes alone, not of the nodes between them.
Few : (X → Later C) → Nat → Stream X → Set
Few g k       (done s)    = ⊤
Few g zero    (yield x s) = replies (g x) ≡ true
Few g (suc k) (yield x s) = (replies (g x) ≡ true) ⊎ Few g k s

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  ≤-both : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
  ≤-both zero    zero    c d p q = q
  ≤-both zero    (suc b) c d p q = ≤-suc c (b + d) (≤-both zero b c d tt q)
  ≤-both (suc a) (suc b) c d p q = ≤-both a b c d p q

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap zero    b c = refl
  swap (suc a) b c = trans (cong suc (swap a b c)) (sym (+-suc b (a + c)))

  last-one : (k w a c : Nat) → c ≤ a → c ≤ k * w + a
  last-one k w a c p = ≤-both zero (k * w) c a tt p

  false-true : {Z : Set} → false ≡ true → Z
  false-true ()

asked-bounded : (g : X → Later C) (w a : Nat) → ((x : X) → Modest w a (g x)) → (k : Nat) (r : Road X) → Few g k (strip r) → asked g r ≤ upstream k r + (k * w + a)
asked-bounded g w a m k       (end s)    few = tt
asked-bounded g w a m k       (step r)   few = asked-bounded g w a m k r few
asked-bounded g w a m zero    (here x r) few = by (replies (g x)) few (m x)
  where
  by : (b : Bool) → b ≡ true → Costs w a b (cost (g x)) → cost (g x) + unless b (asked g r) ≤ a
  by true  e c = subst (_≤ a) (sym (+-zero (cost (g x)))) c
  by false e c = false-true e
asked-bounded g w a m (suc k) (here x r) few = by (replies (g x)) few (m x)
  where
  by : (b : Bool) → (b ≡ true) ⊎ Few g k (strip r) → Costs w a b (cost (g x)) → cost (g x) + unless b (asked g r) ≤ upstream k r + ((w + k * w) + a)
  by true  e       c = subst (_≤ upstream k r + ((w + k * w) + a)) (sym (+-zero (cost (g x))))
    (≤-both zero (upstream k r) (cost (g x)) ((w + k * w) + a) tt (last-one (suc k) w a (cost (g x)) c))
  by false (inl e) c = false-true e
  by false (inr f) c = subst (cost (g x) + asked g r ≤_)
    (trans (swap w (upstream k r) (k * w + a)) (cong (upstream k r +_) (sym (+-assoc w (k * w) a))))
    (≤-both (cost (g x)) w (asked g r) (upstream k r + (k * w + a)) c (asked-bounded g w a m k r f))

-- Some k always does.
few-count : (g : X → Later C) (s : Stream X) → Few g (count s) s
few-count g (yield x s) = inr (few-count g s)
few-count g (done p)    = tt

few-rejected : (g : X → Later C) (s : Stream X) → Few g (rejected g s) s
few-rejected g (done p)    = tt
few-rejected g (yield x s) = by (replies (g x)) refl
  where
  by : (b : Bool) → replies (g x) ≡ b → Few g (unless b (suc (rejected g s))) (yield x s)
  by true  e = e
  by false e = inr (few-rejected g s)

------------------------------------------------------------------------
-- The nodes of a road, from the size of its trees

steps : Road X → Nat
steps (end s)    = zero
steps (step r)   = suc (steps r)
steps (here x r) = steps r

nodes leaves : Tree A → Nat
nodes (ret a)        = 1
nodes (choice i l r) = suc (nodes l + nodes r)
nodes fail           = 1
leaves (ret a)        = 1
leaves (choice i l r) = leaves l + leaves r
leaves fail           = 0

upstream-steps : (k : Nat) (r : Road X) → upstream k r ≤ steps r
upstream-steps k       (end s)    = tt
upstream-steps k       (step r)   = upstream-steps k r
upstream-steps zero    (here x r) = tt
upstream-steps (suc k) (here x r) = upstream-steps k r

private
  -- A measure of roads that a node adds `z` to and an answer adds `y` to
  module Measure {A X : Set} (μ : Road X → Nat) (ν : Tree A → Nat) (z : Nat)
    (at-step : (r : Road X) → μ (step r) ≡ z + μ r) (at-fail : z ≤ ν fail)
    (at-ret : (keep : Keep A X) (n : Nat) (own : Decisions) (a : A) (r : Road X) → μ (step (here (keep n own a) r)) ≡ ν (ret a) + μ r)
    (at-choice : (i : ID) (l r : Tree A) → z + (ν l + ν r) ≤ ν (choice i l r)) where

    fits  : (keep : Keep A X) (n : Nat) (own ε : Decisions) (t : Tree A) (p : Status) (next : Status → Road X) (m : Nat) → ((q : Status) → μ (next q) ≤ m)
          → μ (road keep n own ε t p next) ≤ ν t + m
    fitsC : (d : Maybe Bool) (keep : Keep A X) (n : Nat) (own ε : Decisions) (i : ID) (l r : Tree A) (p : Status) (next : Status → Road X) (m : Nat) → ((q : Status) → μ (next q) ≤ m)
          → μ (roadC keep d n own ε i l r p next) ≤ (ν l + ν r) + m
    fits keep n own ε (ret a)        p next m e = subst (_≤ ν (ret a) + m) (sym (at-ret keep n own a (next p))) (≤-both (ν (ret a)) (ν (ret a)) (μ (next p)) m (≤-refl (ν (ret a))) (e p))
    fits keep n own ε fail           p next m e = subst (_≤ ν fail + m) (sym (at-step (next p))) (≤-both z (ν fail) (μ (next p)) m at-fail (e p))
    fits keep n own ε (choice i l r) p next m e = subst (_≤ ν (choice i l r) + m) (sym (at-step below))
      (≤-trans (z + μ below) (z + ((ν l + ν r) + m)) (ν (choice i l r) + m)
        (≤-both z z (μ below) ((ν l + ν r) + m) (≤-refl z) (fitsC (decided i ε) keep n own ε i l r p next m e))
        (subst (_≤ ν (choice i l r) + m) (+-assoc z (ν l + ν r) m) (≤-both (z + (ν l + ν r)) (ν (choice i l r)) m m (at-choice i l r) (≤-refl m))))
      where below = roadC keep (decided i ε) n own ε i l r p next
    fitsC (just false) keep n own ε i l r p next m e = ≤-trans (μ (road keep n own ε l p next)) (ν l + m) ((ν l + ν r) + m) (fits keep n own ε l p next m e)
      (subst (ν l + m ≤_) (sym (+-assoc (ν l) (ν r) m)) (≤-both (ν l) (ν l) m (ν r + m) (≤-refl (ν l)) (≤-both zero (ν r) m m tt (≤-refl m))))
    fitsC (just true)  keep n own ε i l r p next m e = ≤-trans (μ (road keep n own ε r p next)) (ν r + m) ((ν l + ν r) + m) (fits keep n own ε r p next m e)
      (subst (ν r + m ≤_) (sym (+-assoc (ν l) (ν r) m)) (≤-both zero (ν l) (ν r + m) (ν r + m) tt (≤-refl (ν r + m))))
    fitsC nothing keep zero    own ε i l r p next m e = ≤-both zero (ν l + ν r) (μ (next cut)) m tt (e cut)
    fitsC nothing keep (suc n) own ε i l r p next m e = subst (μ (road keep n ((i , false) ∷ own) ((i , false) ∷ ε) l p rest) ≤_) (sym (+-assoc (ν l) (ν r) m))
      (fits keep n ((i , false) ∷ own) ((i , false) ∷ ε) l p rest (ν r + m) (λ q → fits keep n _ _ r q next m e))
      where rest = λ q → road keep n ((i , true) ∷ own) ((i , true) ∷ ε) r q next

found : Road X → Nat
found r = count (strip r)

road-steps : (keep : Keep A X) (n : Nat) (own ε : Decisions) (t : Tree A) → steps (road keep n own ε t exhausted end) ≤ nodes t
road-steps {X = X} keep n own ε t = subst (steps (road keep n own ε t exhausted end) ≤_) (+-zero (nodes t))
  (Measure.fits {X = X} steps nodes 1 (λ _ → refl) tt (λ _ _ _ _ _ → refl) (λ i l r → ≤-refl (nodes l + nodes r)) keep n own ε t exhausted end zero (λ _ → tt))

road-found : (keep : Keep A X) (n : Nat) (own ε : Decisions) (t : Tree A) → found (road keep n own ε t exhausted end) ≤ leaves t
road-found {X = X} keep n own ε t = subst (found (road keep n own ε t exhausted end) ≤_) (+-zero (leaves t))
  (Measure.fits {X = X} found leaves 0 (λ _ → refl) tt (λ _ _ _ _ _ → refl) (λ i l r → ≤-refl (leaves l + leaves r)) keep n own ε t exhausted end zero (λ _ → tt))

private
  steps-append : (r : Road X) (f : Status → Road X) (m : Nat) → ((q : Status) → steps (f q) ≤ m) → steps (append r f) ≤ steps r + m
  steps-append (end s)    f m e = e s
  steps-append (step r)   f m e = steps-append r f m e
  steps-append (here x r) f m e = steps-append r f m e

flatten-steps : (K : X → Road Y) (L : Nat) → ((x : X) → steps (K x) ≤ L) → (r : Road X) (p : Status) → steps (flatten K r p) ≤ steps r + found r * L
flatten-steps K L e (end s)    p = tt
flatten-steps K L e (step r)   p = flatten-steps K L e r p
flatten-steps K L e (here x r) p = ≤-trans (steps (flatten K (here x r) p)) (steps (K x) + (steps r + found r * L)) (steps r + (L + found r * L))
  (steps-append (K x) _ (steps r + found r * L) (λ q → flatten-steps K L e r (both p q)))
  (subst (steps (K x) + (steps r + found r * L) ≤_) (swap L (steps r) (found r * L)) (≤-both (steps (K x)) L (steps r + found r * L) (steps r + found r * L) (e x) (≤-refl (steps r + found r * L))))

------------------------------------------------------------------------
-- The first success of a road

now-first : (r : Road X) → now (first r) ≡ strip r
now-first (end s)    = refl
now-first (step r)   = now-first r
now-first (here x r) = refl

first-cost : (r : Road X) → cost (first r) ≤ steps r
first-cost (end s)    = tt
first-cost (step r)   = first-cost r
first-cost (here x r) = tt

product-≤ : (a b c d : Nat) → a ≤ b → c ≤ d → a * c ≤ b * d
product-≤ zero    b       c d p q = tt
product-≤ (suc a) (suc b) c d p q = ≤-both c d (a * c) (b * d) q (product-≤ a b c d p q)

sum-≤ : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
sum-≤ = ≤-both

then-≤ : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
then-≤ = ≤-trans
