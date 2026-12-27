{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26J, the hard pairs. Two sessions, each of either store, show words that differ in
-- one exchange: x has the answer v after p, y has it one transition later. Then
--
--   `told-by`, `not-told`  the requests of `Words.Tells` show a difference, and no other
--                 single request does, each from the same two sessions;
--   `budget`      no caller with at most `length p` transitions sees one, however it asks;
--   `stays`       with more there is always one for a caller that goes on;
--   `by-cost`     and for one request for the next answer whose cost is seen.
--
-- `places` and `beginnings` give such sessions for all p, v and r: places of real searches
-- with one stored number, and the beginnings of two searches.
module CA26J.Pairs where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; more-in; state-in; by-rounds-in)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; transitions-in; more-counted-in)
open import CA23C.Trace hiding (told)
open import CA23C.Exact as Listed using ()
open import CA24C.Exact using (notes-alike; replies-alike; watched-alike; no-difference)
open import CA24C.Observed using (notes; replies-in; watched-in)
open import CA24C.Twins using (twin; twin-alike)
open import CA26J.Reached
open import CA26J.Words

private variable
  A : Set

-- What one request shows, and what it costs.
shown : (h : Keeping) (k w : Nat) → SessionIn h A → Shown A
shown h k w x = by (more-in h (k answers-within w) x)
  where
  by : List _ × SessionIn h _ → Shown _
  by (vs , y) = vs , state-in h y

cost : (h : Keeping) (k w : Nat) → SessionIn h A → Nat
cost h k w x = transitions-in (more-counted-in h (k answers-within w) x)

private
  +0 : (m : Nat) → m + 0 ≡ m
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  least-same : (w : Nat) → least w w ≡ w
  least-same zero    = refl
  least-same (suc w) = cong suc (least-same w)

  first : {B : Set} {b c : B} → b ∷ [] ≡ c ∷ [] → b ≡ c
  first {b = b} e = cong (λ { [] → b ; (z ∷ _) → z }) e

shown-is : (h : Keeping) (k w : Nat) (x : SessionIn h A) (u : Word A) → _shows-in_ {h = h} x u → shown h k w x ≡ page k w (as-notes u)
shown-is h k w x u s =
  trans (first (trans (replies-alike h rs x y a) (Listed.replies-are w rs y (subst (_≤ w) (sym (+0 w)) (≤-refl w)))))
    (trans (cong (page k w) (trans (sym (notes-alike h w x y a)) (s w))) (page-up-to k w (as-notes u)))
  where
  rs = (k answers-within w) ∷ []
  y  = twin h x
  a  = twin-alike h x

cost-is : (h : Keeping) (k w : Nat) (x : SessionIn h A) (u : Word A) → _shows-in_ {h = h} x u → cost h k w x ≡ made (read k w (as-notes u))
cost-is {A = A} h k w x u s =
  trans (sym (here (least-same w))) (trans (cong spent-first (trans (watched-alike h by-quota w once x y a) (Listed.from-notes by-quota (λ n m l → l , ≤-refl n) w w once y (≤-refl w))))
    (trans (cong (λ m → made (read k m (trace w y))) (least-same w)) (trans (cong (λ t → made (read k w t)) (trans (sym (notes-alike h w x y a)) (s w))) (made-up-to k w (as-notes u)))))
  where
  y = twin h x
  a = twin-alike h x
  once : Plan A
  once = asks (k answers-within w) λ _ → stop
  spent-first : List (Reply A) → Nat
  spent-first []                 = 0
  spent-first (reply _ _ m ∷ _) = m
  show : ReplyIn h A → List (Reply A)
  show (reply-in vs z m) = reply vs (state-in h z) m ∷ []
  by : (r : ReplyIn h A) → spent-first (show r) ≡ transitions-in r
  by (reply-in _ _ _) = refl
  here : {m : Nat} → m ≡ w → spent-first (show (more-counted-in h (k answers-within m) x)) ≡ cost h k w x
  here refl = by (more-counted-in h (k answers-within w) x)

------------------------------------------------------------------------
-- Two sessions that show the exchange

module Hard (h h′ : Keeping) (p : Word A) (v : A) (r : Word A) (x : SessionIn h A) (y : SessionIn h′ A)
            (x-shows : _shows-in_ {h = h} x (Exchange.early p v r)) (y-shows : _shows-in_ {h = h′} y (Exchange.late p v r)) where

  told-by : (k w : Nat) → Tells p r k w → shown h k w x ≡ shown h′ k w y → ⊥
  told-by k w t e = tells v r p k w t (trans (sym (shown-is h k w x _ x-shows)) (trans e (shown-is h′ k w y _ y-shows)))

  not-told : (k w : Nat) → (Tells p r k w → ⊥) → shown h k w x ≡ shown h′ k w y
  not-told k w n = trans (shown-is h k w x _ x-shows) (trans (no-other v r p k w n) (sym (shown-is h′ k w y _ y-shows)))

  -- A page for as many answers as transitions shows it for one budget only.
  larger-pages : (w : Nat) → suc (suc (length p)) ≤ w → shown h w w x ≡ shown h′ w w y
  larger-pages w l = not-told w w λ
    { (inl (e , _))       → too-far (length p) w l e
    ; (inr (_ , (e , _))) → few-answers w l e }
    where
    never : (n : Nat) → suc n ≤ n → ⊥
    never (suc n) l = never n l
    too-far : (n w : Nat) → suc (suc n) ≤ w → w ≡ suc n → ⊥
    too-far n .(suc n) l refl = never n l
    at-most : (p : Word A) → number-of-answers p ≤ length p
    at-most []            = tt
    at-most (nothing ∷ p) = ≤-suc (number-of-answers p) (length p) (at-most p)
    at-most (just _ ∷ p)  = at-most p
    trans-≤ : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
    trans-≤ zero    b       c       _ _ = tt
    trans-≤ (suc a) (suc b) (suc c) l m = trans-≤ a b c l m
    few-answers : (w : Nat) → suc (suc (length p)) ≤ w → w ≡ suc (number-of-answers p) → ⊥
    few-answers w l e = never (length p) (trans-≤ (suc (length p)) (number-of-answers p) (length p) (subst (suc (suc (length p)) ≤_) e l) (at-most p))

  -- No caller with at most `length p` transitions sees a difference.
  budget : (q : Nat) → q ≤ length p → (c : Charge) → Fair c → (P : Plan A) → watched-in h c q P x ≡ watched-in h′ c q P y
  budget q l = no-difference h h′ x y q (trans (x-shows q) (trans (same-before v r p q l) (sym (y-shows q))))

  -- With more, the notes always differ, so CA23C's list `steps q` shows it (CA24C.told-apart).
  stays : (q : Nat) → suc (length p) ≤ q → notes h q x ≡ notes h′ q y → ⊥
  stays q l e = other-after v r p q l (trans (sym (x-shows q)) (trans e (y-shows q)))

  by-cost : (m : Nat) → (cost h (suc (number-of-answers p)) (suc (suc (length p)) + m) x ≡ suc (length p)) × (cost h′ (suc (number-of-answers p)) (suc (suc (length p)) + m) y ≡ suc (suc (length p)))
  by-cost m = trans (cost-is h _ _ x _ x-shows) (cost-early v r p m) , trans (cost-is h′ _ _ y _ y-shows) (cost-late v r p m)

------------------------------------------------------------------------
-- Real searches that do

module _ (p : Word A) (v : A) (r : Word A) where

  open Exchange p v r

  -- Both places have one stored number and one first limit.
  one-number : (place-of early ≡ place-of late) × (limit early ≡ limit late)
  one-number = cong suc same-length , same-length

  module Places (h h′ : Keeping) = Hard h h′ p v r (at-place h early) (at-place h′ late) (place-shows h early) (place-shows h′ late)

  private
    pad-in : (n : Nat) (p u : Word A) → pad n (p ++ u) ≡ pad n p ++ u
    pad-in zero    p u = refl
    pad-in (suc n) p u = cong (nothing ∷_) (pad-in n p u)

    n = place-of early

  -- From the beginning of both searches the exchange comes after as many silent transitions
  -- more. No request before it, and no choice of an earlier place, is needed.
  module Beginnings (h h′ : Keeping) = Hard h h′ (pad n p) v r (by-rounds-in h (limit early) (search-for early)) (by-rounds-in h′ (limit late) (search-for late))
    (λ q → trans (beginning-shows h early q) (cong (λ u → up-to q (as-notes u)) (pad-in n p _)))
    (λ q → trans (beginning-shows h′ late q) (cong (λ u → up-to q (as-notes u)) (trans (cong (λ m → pad m late) (sym (fst one-number))) (pad-in n p _))))
