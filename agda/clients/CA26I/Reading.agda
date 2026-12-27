{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26I, one probe, for any session of either store. What it gives is read from CA24C's
-- notes of the session, and what holds is proved for notes:
--
--   `grows`, `none-at-first`   the number of answers grows with the quota, from 0;
--   `no-further`  a request for k answers makes no transition after the k-th;
--   `just-enough` and the transitions that it did make are a quota that gives as many.
module CA26I.Reading where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; more-in; state-in)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; uncounted-in; transitions-in; more-counted-in)
open import CA13D.Arithmetic using (_-_)
open import CA21A.Exact using (same-reply-in)
open import CA23C.Trace
open import CA23C.Exact as Listed using ()
open import CA24C.Exact using (notes-alike; watched-alike)
open import CA24C.Observed using (notes; notes-if; watched-in)
open import CA24C.Twins using (twin; twin-alike)

private variable
  A : Set

-- How many answers a probe gives, and the transitions that it makes.
gives costs : (h : Keeping) (k : Nat) → SessionIn h A → Nat → Nat
gives h k x w = length (fst (more-in h (k answers-within w) x))
costs h k x w = transitions-in (more-counted-in h (k answers-within w) x)

-- The same from notes.
gives-from costs-from : (k : Nat) → Trace A → Nat → Nat
gives-from k t w = length (found (read k w t))
costs-from k t w = made (read k w t)

------------------------------------------------------------------------
-- By CA24C, a caller who makes this one request sees what the notes say

private
  least-same : (w : Nat) → least w w ≡ w
  least-same zero    = refl
  least-same (suc w) = cong suc (least-same w)

  -- Of the first reply, the number of answers and the cost.
  figures : List (Reply A) → Nat × Nat
  figures []                  = 0 , 0
  figures (reply vs _ m ∷ _) = length vs , m

  once : (k w : Nat) → Plan A
  once k w = asks (k answers-within w) λ _ → stop

  on-session : (h : Keeping) (k w : Nat) (x : SessionIn h A) → figures (watched-in h by-quota w (once k w) x) ≡ (gives h k x w , costs h k x w)
  on-session h k w x = trans (seen (least w w)) (trans (cong (λ m → length (fst (uncounted-in (more-counted-in h (k answers-within m) x))) , costs h k x m) (least-same w))
      (cong (λ r → length (fst r) , costs h k x w) (same-reply-in h (k answers-within w) x)))
    where
    show : ReplyIn h _ → List (Reply _)
    show (reply-in vs y m) = reply vs (state-in h y) m ∷ []
    by : (r : ReplyIn h _) → figures (show r) ≡ (length (fst (uncounted-in r)) , transitions-in r)
    by (reply-in vs y m) = refl
    seen : (m : Nat) → figures (show (more-counted-in h (k answers-within m) x)) ≡ (length (fst (uncounted-in (more-counted-in h (k answers-within m) x))) , costs h k x m)
    seen m = by (more-counted-in h (k answers-within m) x)

  on-notes : (k w : Nat) (t : Trace A) → figures (watched-from by-quota w (once k w) t) ≡ (gives-from k t w , costs-from k t w)
  on-notes k w t = cong (λ m → gives-from k t m , costs-from k t m) (least-same w)

  both-figures : (h : Keeping) (q k w : Nat) (x : SessionIn h A) → w ≤ q → (gives h k x w , costs h k x w) ≡ (gives-from k (notes h q x) w , costs-from k (notes h q x) w)
  both-figures h q k w x p =
    trans (sym (on-session h k w x)) (trans (cong figures (trans (watched-alike h by-quota w (once k w) x y a)
      (trans (Listed.from-notes by-quota (λ v m l → l , ≤-refl v) w q (once k w) y p) (cong (watched-from by-quota w (once k w)) (sym (notes-alike h q x y a))))))
      (on-notes k w (notes h q x)))
    where
    y = twin h x
    a = twin-alike h x

gives-is : (h : Keeping) (q k w : Nat) (x : SessionIn h A) → w ≤ q → gives h k x w ≡ gives-from k (notes h q x) w
gives-is h q k w x p = cong fst (both-figures h q k w x p)

costs-is : (h : Keeping) (q k w : Nat) (x : SessionIn h A) → w ≤ q → costs h k x w ≡ costs-from k (notes h q x) w
costs-is h q k w x p = cong snd (both-figures h q k w x p)

------------------------------------------------------------------------
-- On notes

private
  from-grows : (k i j : Nat) (t : Trace A) → i ≤ j → gives-from k t i ≤ gives-from k t j
  from-grows zero    i       j       t            p = tt
  from-grows (suc k) zero    j       t            p = tt
  from-grows (suc k) (suc i) (suc j) ended        p = tt
  from-grows (suc k) (suc i) (suc j) going        p = tt
  from-grows (suc k) (suc i) (suc j) (silent t)   p = from-grows (suc k) i j t p
  from-grows (suc k) (suc i) (suc j) (yields _ t) p = from-grows k i j t p

  from-most : (k w : Nat) (t : Trace A) → gives-from k t w ≤ k
  from-most zero    w       t            = tt
  from-most (suc k) zero    t            = tt
  from-most (suc k) (suc w) ended        = tt
  from-most (suc k) (suc w) going        = tt
  from-most (suc k) (suc w) (silent t)   = from-most (suc k) w t
  from-most (suc k) (suc w) (yields _ t) = from-most k w t

  from-within : (k w : Nat) (t : Trace A) → costs-from k t w ≤ w
  from-within zero    w       t            = tt
  from-within (suc k) zero    t            = tt
  from-within (suc k) (suc w) ended        = tt
  from-within (suc k) (suc w) going        = tt
  from-within (suc k) (suc w) (silent t)   = from-within (suc k) w t
  from-within (suc k) (suc w) (yields _ t) = from-within k w t

  from-no-further : (k e w : Nat) (t : Trace A) → k ≤ gives-from k t e → costs-from k t w ≤ e
  from-no-further zero    e       w       t            p = tt
  from-no-further (suc k) (suc e) zero    t            p = tt
  from-no-further (suc k) (suc e) (suc w) (silent t)   p = from-no-further (suc k) e w t p
  from-no-further (suc k) (suc e) (suc w) (yields _ t) p = from-no-further k e w t p
  from-no-further (suc k) (suc e) (suc w) ended        ()
  from-no-further (suc k) (suc e) (suc w) going        ()

  from-just-enough : (k w : Nat) (t : Trace A) → gives-from k t (costs-from k t w) ≡ gives-from k t w
  from-just-enough zero    w       t            = refl
  from-just-enough (suc k) zero    t            = refl
  from-just-enough (suc k) (suc w) ended        = refl
  from-just-enough (suc k) (suc w) going        = refl
  from-just-enough (suc k) (suc w) (silent t)   = from-just-enough (suc k) w t
  from-just-enough (suc k) (suc w) (yields _ t) = cong suc (from-just-enough k w t)

------------------------------------------------------------------------
-- So on any session

module _ (h : Keeping) (k : Nat) (x : SessionIn h A) where

  grows : (i j : Nat) → i ≤ j → gives h k x i ≤ gives h k x j
  grows i j p = subst (_≤ gives h k x j) (sym (gives-is h j k i x p)) (subst (gives-from k (notes h j x) i ≤_) (sym (gives-is h j k j x (≤-refl j))) (from-grows k i j (notes h j x) p))

  none-at-first : gives h k x 0 ≡ 0
  none-at-first = trans (gives-is h 0 k 0 x tt) (none k)
    where
    none : (k : Nat) → gives-from k (notes h 0 x) 0 ≡ 0
    none zero    = refl
    none (suc k) = refl

  at-most-k : (w : Nat) → gives h k x w ≤ k
  at-most-k w = subst (_≤ k) (sym (gives-is h w k w x (≤-refl w))) (from-most k w (notes h w x))

  within-quota : (w : Nat) → costs h k x w ≤ w
  within-quota w = subst (_≤ w) (sym (costs-is h w k w x (≤-refl w))) (from-within k w (notes h w x))

  no-further : (e w q : Nat) → e ≤ q → w ≤ q → k ≤ gives h k x e → costs h k x w ≤ e
  no-further e w q p r l = subst (_≤ e) (sym (costs-is h q k w x r)) (from-no-further k e w (notes h q x) (subst (k ≤_) (gives-is h q k e x p) l))

  just-enough : (w : Nat) → gives h k x (costs h k x w) ≡ gives h k x w
  just-enough w = trans (gives-is h w k (costs h k x w) x (within-quota w)) (trans (cong (gives-from k (notes h w x)) (costs-is h w k w x (≤-refl w)))
    (trans (from-just-enough k w (notes h w x)) (sym (gives-is h w k w x (≤-refl w)))))
