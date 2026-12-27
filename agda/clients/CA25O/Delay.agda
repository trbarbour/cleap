{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25O, a list of first successes served by two ways: a plain one while the client has seen
-- nothing, and another one afterwards. The first success of the first tree need not give an answer,
-- since the client goes on from its pairs and may fail there, or the second tree has none for it.
module CA25O.Delay where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; onto)
open import CA13A.Stream using (Stream ; yield ; done)
open import CA22J.Flow using (Next ; placed)
open import CA23R.Streams

private variable
  A C X : Set

Way : Set → Set → Set
Way X C = X → Status → Next C → Stream C

-- How many successes without an answer are waited for: any number, or no more than so many
data Patience : Set where
  always : Patience
  only   : Nat → Patience

-- The answers of a success that is served while nothing was seen are passed on one by one. The
-- next success is served the plain way only if there was none.
waiting : Patience → (plain others : Way X C) → Stream X → Status → Stream C
until   : Patience → (plain others : Way X C) → Stream X → Stream C → Stream C
waiting w              plain others (done s)    p = done (both p s)
waiting always         plain others (yield x s) p = until always plain others s (plain x p done)
waiting (only zero)    plain others (yield x s) p = each others (yield x s) p
waiting (only (suc k)) plain others (yield x s) p = until (only k) plain others s (plain x p done)
until w plain others s (yield c t) = yield c (onto exhausted t λ q → each others s q)
until w plain others s (done q)    = waiting w plain others s q

------------------------------------------------------------------------
-- It means what each success means, in turn.

private
  onto-end : (p s : Status) (cs : List C) (f : Next C) → onto exhausted (onto p (encode cs s) done) f ≡ onto p (encode cs s) f
  onto-end p s []       f = refl
  onto-end p s (c ∷ cs) f = cong (yield c) (onto-end p s cs f)

waiting-means : (w : Patience) (plain others : Way X C) (R : X → Outcome C) → ((x : X) → Means (plain x) (R x))
              → (xs : List X) (s : Status) → All (λ x → Means (others x) (R x)) xs → (p : Status) → waiting w plain others (encode xs s) p ≡ placed (goes R xs s) p done
until-means   : (w : Patience) (plain others : Way X C) (R : X → Outcome C) → ((x : X) → Means (plain x) (R x))
              → (xs : List X) (s : Status) → All (λ x → Means (others x) (R x)) xs → (o : Outcome C) (p : Status)
              → until w plain others (encode xs s) (placed o p done) ≡ placed (join o (goes R xs s)) p done
waiting-means w              plain others R e []       s a       p = refl
waiting-means always         plain others R e (x ∷ xs) s (_ , a) p = trans (cong (until always plain others (encode xs s)) (e x p done)) (until-means always plain others R e xs s a (R x) p)
waiting-means (only zero)    plain others R e (x ∷ xs) s a       p = each-means others R (x ∷ xs) s a p
waiting-means (only (suc k)) plain others R e (x ∷ xs) s (_ , a) p = trans (cong (until (only k) plain others (encode xs s)) (e x p done)) (until-means (only k) plain others R e xs s a (R x) p)
until-means w plain others R e xs s a (outcome []       q) p = trans (waiting-means w plain others R e xs s a (both p q)) (sym (placed-join (outcome [] q) (goes R xs s) p done))
until-means w plain others R e xs s a (outcome (c ∷ cs) q) p = trans (cong (yield c) (trans (onto-end p q cs _) (next-same p (encode cs q) (λ r → each-means others R xs s a r))))
  (sym (placed-join (outcome (c ∷ cs) q) (goes R xs s) p done))

------------------------------------------------------------------------
-- What happens on the way: the answers, and notes of what was asked for between them

data Event (C : Set) : Set where
  answer : C → Event C
  asks   : Event C   -- whether the record may be used
  uses   : Event C   -- the record

-- Nothing was asked for before the first answer, or before the end if there is none.
Quiet : Stream (Event C) → Set
Quiet (yield (answer _) s) = ⊤
Quiet (yield asks s)       = ⊥
Quiet (yield uses s)       = ⊥
Quiet (done p)             = ⊤

seen : Stream (Event C) → Stream C
seen (yield (answer c) s) = yield c (seen s)
seen (yield asks s)       = seen s
seen (yield uses s)       = seen s
seen (done p)             = done p

told : Stream C → Stream (Event C)
told (yield c s) = yield (answer c) (told s)
told (done p)    = done p

-- A way that makes no notes, and one that notes the question and, after a yes, the record
silent : Way X C → Way X (Event C)
silent f x p next = onto exhausted (told (f x p done)) next

noting : (X → Bool) → (yes no : Way X C) → Way X (Event C)
noting allow yes no x p next = yield asks (by (allow x))
  module Noting where
  by : Bool → Stream (Event _)
  by true  = yield uses (silent yes x p next)
  by false = silent no x p next

-- Without a limit nothing is asked for before an answer, whatever the other way does.
always-quiet : (plain : Way X C) (others : Way X (Event C)) (s : Stream X) (p : Status) → Quiet (waiting always (silent plain) others s p)
always-quiet plain others (done s)    p = tt
always-quiet plain others (yield x s) p = go (plain x p done)
  where
  go : (t : Stream _) → Quiet (until always (silent plain) others s (onto exhausted (told t) done))
  go (yield c t) = tt
  go (done q)    = always-quiet plain others s q

------------------------------------------------------------------------
-- The notes change nothing.

private
  seen-silent : (t : Stream C) (f : Next (Event C)) (g : Next C) → ((q : Status) → seen (f q) ≡ g q) → seen (onto exhausted (told t) f) ≡ onto exhausted t g
  seen-silent (yield c t) f g e = cong (yield c) (seen-silent t f g e)
  seen-silent (done q)    f g e = e q

  again : (t : Stream C) (f : Next (Event C)) → onto exhausted (onto exhausted (told t) done) f ≡ onto exhausted (told t) f
  again (yield c t) f = cong (yield (answer c)) (again t f)
  again (done q)    f = refl

  -- A flow that means something doesn't care whether it gets what comes next at once.
  at-the-end : (f : Status → Next C → Stream C) (o : Outcome C) → Means f o → (p : Status) (g : Next C) → onto exhausted (f p done) g ≡ f p g
  at-the-end f (outcome cs s) e p g = trans (cong (λ t → onto exhausted t g) (e p done)) (trans (onto-end p s cs g) (sym (e p g)))

by-verdict : Bool → (yes no : Way X C) → Way X C
by-verdict true  yes no = yes
by-verdict false yes no = no

module _ (allow : X → Bool) (plain yes no : Way X C) (R : X → Outcome C) where

  private
    chosen : Way X C
    chosen x = by-verdict (allow x) yes no x
    noted : Way X (Event C)
    noted = noting allow yes no

    noted-each : (xs : List X) (s : Status) → All (λ x → Means (chosen x) (R x)) xs → (p : Status) → seen (each noted (encode xs s) p) ≡ each chosen (encode xs s) p
    noted-each []       s a       p = refl
    noted-each (x ∷ xs) s (m , a) p = by (allow x) m
      where
      by : (b : Bool) → Means (by-verdict b yes no x) (R x) → seen (Noting.by allow yes no x p (λ q → each noted (encode xs s) q) b) ≡ by-verdict b yes no x p (λ q → each chosen (encode xs s) q)
      by true  m = trans (seen-silent (yes x p done) _ _ (noted-each xs s a)) (at-the-end (yes x) (R x) m p _)
      by false m = trans (seen-silent (no x p done) _ _ (noted-each xs s a)) (at-the-end (no x) (R x) m p _)

  notes-change-nothing : (w : Patience) (xs : List X) (s : Status) → All (λ x → Means (chosen x) (R x)) xs
                       → (p : Status) → seen (waiting w (silent plain) noted (encode xs s) p) ≡ waiting w plain chosen (encode xs s) p
  until-noted          : (w : Patience) (xs : List X) (s : Status) → All (λ x → Means (chosen x) (R x)) xs
                       → (t : Stream C) → seen (until w (silent plain) noted (encode xs s) (onto exhausted (told t) done)) ≡ until w plain chosen (encode xs s) t
  notes-change-nothing w              []       s a       p = refl
  notes-change-nothing (only zero)    (x ∷ xs) s a       p = noted-each (x ∷ xs) s a p
  notes-change-nothing always         (x ∷ xs) s (_ , a) p = until-noted always xs s a (plain x p done)
  notes-change-nothing (only (suc k)) (x ∷ xs) s (_ , a) p = until-noted (only k) xs s a (plain x p done)
  until-noted w xs s a (yield c t) = cong (yield c) (trans (cong seen (again t _)) (seen-silent t _ _ (noted-each xs s a)))
  until-noted w xs s a (done q)    = notes-change-nothing w xs s a q
