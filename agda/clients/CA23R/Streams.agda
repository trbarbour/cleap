{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23R, tools for streams whose client goes on at every success. A flow gets the fuel that
-- is left, the decisions, a value, the status of all that lies before and what comes next. What
-- it means is an outcome, put after that status and before the next one.
module CA23R.Streams where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; onto)
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Priced using (Worker ; walk ; walkC ; traces ; joined)
open import CA22J.Flow using (Next ; placed)

private variable
  A B C X : Set

Flow : Set → Set → Set
Flow A C = Nat → Decisions → A → Status → Next C → Stream C

-- The flow means this outcome.
Means : (Status → Next C → Stream C) → Outcome C → Set
Means f o = (p : Status) (next : Next _) → f p next ≡ placed o p next

------------------------------------------------------------------------
-- Joins

private
  both-assoc : (p q r : Status) → both p (both q r) ≡ both (both p q) r
  both-assoc exhausted q r = refl
  both-assoc cut       q r = refl

  both-swap : (p q r : Status) → both p (both q r) ≡ both q (both p r)
  both-swap exhausted q         r = refl
  both-swap cut       exhausted r = refl
  both-swap cut       cut       r = refl

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  outcomes : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  outcomes refl refl = refl

  join-assoc : (o p q : Outcome A) → join o (join p q) ≡ join (join o p) q
  join-assoc o p q = outcomes (sym (++-assoc (answers o) (answers p) (answers q))) (both-assoc (status o) (status p) (status q))

next-same : (p : Status) (s : Stream C) {f g : Next C} → ((q : Status) → f q ≡ g q) → onto p s f ≡ onto p s g
next-same p (yield v s) e = cong (yield v) (next-same p s e)
next-same p (done q)    e = e (both p q)

placed-join : (o q : Outcome C) (p : Status) (next : Next C) → placed (join o q) p next ≡ placed o p (λ r → placed q r next)
placed-join (outcome xs s) (outcome ys t) p next = front xs
  where
  back : (ys : List _) → onto p (encode ys (both s t)) next ≡ onto (both p s) (encode ys t) next
  back []       = cong next (both-assoc p s t)
  back (y ∷ ys) = cong (yield y) (back ys)
  front : (xs : List _) → onto p (encode (xs ++ ys) (both s t)) next ≡ onto p (encode xs s) (λ r → onto r (encode ys t) next)
  front []       = back ys
  front (x ∷ xs) = cong (yield x) (front xs)

placed-alone : (o : Outcome C) → placed o exhausted done ≡ encode (answers o) (status o)
placed-alone (outcome xs s) = go xs
  where
  go : (xs : List _) → onto exhausted (encode xs s) done ≡ encode xs s
  go []       = refl
  go (x ∷ xs) = cong (yield x) (go xs)

in-turn : {f g : Status → Next C → Stream C} (o q : Outcome C) → Means f o → Means g q → Means (λ p next → f p λ r → g r next) (join o q)
in-turn {f = f} {g} o q e e′ p next = trans (e p _) (trans (next-same p (encode (answers o) (status o)) (λ r → e′ r next)) (sym (placed-join o q p next)))

------------------------------------------------------------------------
-- A tree as a stream, with a flow at every success. It gets all decisions of the place.

through  : Flow A C → Nat → Decisions → Tree A → Status → Next C → Stream C
throughC : Flow A C → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Status → Next C → Stream C
through h n ε (ret a)        p next = h n ε a p next
through h n ε (choice i l r) p next = throughC h (decided i ε) n ε i l r p next
through h n ε fail           p next = next p
throughC h (just false) n       ε i l r p next = through h n ε l p next
throughC h (just true)  n       ε i l r p next = through h n ε r p next
throughC h nothing      zero    ε i l r p next = next cut
throughC h nothing      (suc n) ε i l r p next = through h n ((i , false) ∷ ε) l p λ q → through h n ((i , true) ∷ ε) r q next

-- `δ` is the caller's, and `own` was decided since. A worker gets `own` alone.
through-means  : (δ : Decisions) (h : Flow A C) (r : Worker A C) → ((m : Nat) (own : Decisions) (a : A) → Means (h m (own ++ δ) a) (r m own a))
               → (n : Nat) (own : Decisions) (t : Tree A) → Means (through h n (own ++ δ) t) (walk r n own (own ++ δ) t)
through-meansC : (d : Maybe Bool) (δ : Decisions) (h : Flow A C) (r : Worker A C) → ((m : Nat) (own : Decisions) (a : A) → Means (h m (own ++ δ) a) (r m own a))
               → (n : Nat) (own : Decisions) (i : ID) (t u : Tree A) → Means (throughC h d n (own ++ δ) i t u) (walkC r d n own (own ++ δ) i t u)
through-means δ h r e n own (ret a)        = e n own a
through-means δ h r e n own (choice i t u) = through-meansC (decided i (own ++ δ)) δ h r e n own i t u
through-means δ h r e n own fail           exhausted next = refl
through-means δ h r e n own fail           cut       next = refl
through-meansC (just false) δ h r e n       own i t u = through-means δ h r e n own t
through-meansC (just true)  δ h r e n       own i t u = through-means δ h r e n own u
through-meansC nothing      δ h r e zero    own i t u exhausted next = refl
through-meansC nothing      δ h r e zero    own i t u cut       next = refl
through-meansC nothing      δ h r e (suc n) own i t u = in-turn (walk r n ((i , false) ∷ own) ((i , false) ∷ own ++ δ) t) (walk r n ((i , true) ∷ own) ((i , true) ∷ own ++ δ) u) (through-means δ h r e n ((i , false) ∷ own) t) (through-means δ h r e n ((i , true) ∷ own) u)

------------------------------------------------------------------------
-- The successes of a tree, one by one, each with its own decisions and the fuel it has left

successes  : Nat → Decisions → Decisions → Tree A → Status → Next (Trace A) → Stream (Trace A)
successesC : Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Status → Next (Trace A) → Stream (Trace A)
successes n own ε (ret a)        p next = yield (trace a own n) (next p)
successes n own ε (choice i l r) p next = successesC (decided i ε) n own ε i l r p next
successes n own ε fail           p next = next p
successesC (just false) n       own ε i l r p next = successes n own ε l p next
successesC (just true)  n       own ε i l r p next = successes n own ε r p next
successesC nothing      zero    own ε i l r p next = next cut
successesC nothing      (suc n) own ε i l r p next = successes n ((i , false) ∷ own) ((i , false) ∷ ε) l p λ q → successes n ((i , true) ∷ own) ((i , true) ∷ ε) r q next

successes-mean  : (n : Nat) (own ε : Decisions) (t : Tree A) → Means (successes n own ε t) (walk traces n own ε t)
successes-meanC : (d : Maybe Bool) (n : Nat) (own ε : Decisions) (i : ID) (l r : Tree A) → Means (successesC d n own ε i l r) (walkC traces d n own ε i l r)
successes-mean n own ε (ret a)        exhausted next = refl
successes-mean n own ε (ret a)        cut       next = refl
successes-mean n own ε (choice i l r) = successes-meanC (decided i ε) n own ε i l r
successes-mean n own ε fail           exhausted next = refl
successes-mean n own ε fail           cut       next = refl
successes-meanC (just false) n       own ε i l r = successes-mean n own ε l
successes-meanC (just true)  n       own ε i l r = successes-mean n own ε r
successes-meanC nothing      zero    own ε i l r exhausted next = refl
successes-meanC nothing      zero    own ε i l r cut       next = refl
successes-meanC nothing      (suc n) own ε i l r = in-turn (walk traces n ((i , false) ∷ own) ((i , false) ∷ ε) l) (walk traces n ((i , true) ∷ own) ((i , true) ∷ ε) r) (successes-mean n ((i , false) ∷ own) ((i , false) ∷ ε) l) (successes-mean n ((i , true) ∷ own) ((i , true) ∷ ε) r)

------------------------------------------------------------------------
-- A client that goes through a list of successes. Its meaning is that of the walk with the same
-- client at every success.

goes : (X → Outcome C) → List X → Status → Outcome C
goes R []       s = outcome [] s
goes R (x ∷ xs) s = join (R x) (goes R xs s)

goes-both : (R : X → Outcome C) (xs ys : List X) (p q : Status) → goes R (xs ++ ys) (both p q) ≡ join (goes R xs p) (goes R ys q)
goes-both R []       ys p q = later ys
  where
  later : (ys : List _) → goes R ys (both p q) ≡ join (outcome [] p) (goes R ys q)
  later []       = refl
  later (y ∷ ys) = trans (cong (join (R y)) (later ys)) (outcomes refl (both-swap (status (R y)) p (status (goes R ys q))))
goes-both R (x ∷ xs) ys p q = trans (cong (join (R x)) (goes-both R xs ys p q)) (join-assoc (R x) (goes R xs p) (goes R ys q))

goes-walk  : (R : Trace A → Outcome C) (n : Nat) (own ε : Decisions) (t : Tree A) → let o = walk traces n own ε t in goes R (answers o) (status o) ≡ walk (λ m o a → R (trace a o m)) n own ε t
goes-walkC : (d : Maybe Bool) (R : Trace A → Outcome C) (n : Nat) (own ε : Decisions) (i : ID) (l r : Tree A)
           → let o = walkC traces d n own ε i l r in goes R (answers o) (status o) ≡ walkC (λ m o a → R (trace a o m)) d n own ε i l r
goes-walk R n own ε (ret a)        = alone (R (trace a own n))
  where
  ++-[] : (xs : List X) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)
  both-end : (p : Status) → both p exhausted ≡ p
  both-end exhausted = refl
  both-end cut       = refl
  alone : (o : Outcome _) → join o (outcome [] exhausted) ≡ o
  alone (outcome xs s) = outcomes (++-[] xs) (both-end s)
goes-walk R n own ε (choice i l r) = goes-walkC (decided i ε) R n own ε i l r
goes-walk R n own ε fail           = refl
goes-walkC (just false) R n       own ε i l r = goes-walk R n own ε l
goes-walkC (just true)  R n       own ε i l r = goes-walk R n own ε r
goes-walkC nothing      R zero    own ε i l r = refl
goes-walkC nothing      R (suc n) own ε i l r = trans (goes-both R (answers L) (answers N) (status L) (status N)) (joined (goes-walk R n _ _ l) (goes-walk R n _ _ r))
  where
  L = walk traces n ((i , false) ∷ own) ((i , false) ∷ ε) l
  N = walk traces n ((i , true) ∷ own) ((i , true) ∷ ε) r

-- A list and its status, element by element
along : (X → Status → Next C → Stream C) → List X → Status → Status → Next C → Stream C
along f []       s p next = next (both p s)
along f (x ∷ xs) s p next = f x p λ q → along f xs s q next

along-means : (f : X → Status → Next C → Stream C) (R : X → Outcome C) → ((x : X) → Means (f x) (R x)) → (xs : List X) (s : Status) → Means (along f xs s) (goes R xs s)
along-means f R e []       s p next = refl
along-means f R e (x ∷ xs) s = in-turn (R x) (goes R xs s) (e x) (along-means f R e xs s)

-- The same as a stream. The first element may be served in a way of its own.
each : (X → Status → Next C → Stream C) → Stream X → Status → Stream C
each f (yield x s) p = f x p λ q → each f s q
each f (done s)    p = done (both p s)

but-first : (first others : X → Status → Next C → Stream C) → Stream X → Status → Stream C
but-first first others (yield x s) p = first x p λ q → each others s q
but-first first others (done s)    p = done (both p s)

All : (X → Set) → List X → Set
All P []       = ⊤
All P (x ∷ xs) = P x × All P xs

each-means : (f : X → Status → Next C → Stream C) (R : X → Outcome C) (xs : List X) (s : Status) → All (λ x → Means (f x) (R x)) xs
           → (p : Status) → each f (encode xs s) p ≡ placed (goes R xs s) p done
each-means f R []       s _       p = refl
each-means f R (x ∷ xs) s (e , a) p = trans (e p _) (trans (next-same p (encode (answers (R x)) (status (R x))) (λ q → each-means f R xs s a q)) (sym (placed-join (R x) (goes R xs s) p done)))

but-first-means : (g f : X → Status → Next C → Stream C) (R : X → Outcome C) (xs : List X) (s : Status) → ((x : X) → Means (g x) (R x)) → All (λ x → Means (f x) (R x)) xs
                → (p : Status) → but-first g f (encode xs s) p ≡ placed (goes R xs s) p done
but-first-means g f R []       s e _       p = refl
but-first-means g f R (x ∷ xs) s e (_ , a) p = trans (e x p _) (trans (next-same p (encode (answers (R x)) (status (R x))) (λ q → each-means f R xs s a q)) (sym (placed-join (R x) (goes R xs s) p done)))
