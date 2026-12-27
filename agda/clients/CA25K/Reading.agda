{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25K, each probe answered from the notes of a snapshot, on either store. So the rest
-- of the step is about notes. Nothing is asked of a session.
module CA25K.Reading where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11J.Rounds using (Session; Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; more-in; state-in)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; more-counted-in)
open import CA13D.Arithmetic using (_-_)
open import CA23C.Trace hiding (told)
open import CA23C.Exact as Listed using ()
open import CA24C.Observed
open import CA24C.Exact using (notes-alike; replies-alike; watched-alike)
open import CA24C.Twins using (twin; twin-alike)
open import CA25K.Probing

private variable
  A : Set

shown-of : Read A → Shown A
shown-of r = found r , shows (rest r)

reply-of : Read A → Reply A
reply-of r = reply (found r) (shows (rest r)) (made r)

private
  +0 : (m : Nat) → m + zero ≡ m
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  least-same : (w : Nat) → least w w ≡ w
  least-same zero    = refl
  least-same (suc w) = cong suc (least-same w)

  first : {B : Set} {a b : B} → a ∷ [] ≡ b ∷ [] → a ≡ b
  first {a = a} e = cong (λ { [] → a ; (x ∷ _) → x }) e

  quota-fair : Fair by-quota
  quota-fair w m p = p , ≤-refl w

look-is : (h : Keeping) (q k w : Nat) (x : SessionIn h A) → w ≤ q → look h (k answers-within w) x ≡ shown-of (read k w (notes h q x))
look-is h q k w x p = trans (first (trans (replies-alike h rs x y a) (Listed.replies-are q rs y (subst (_≤ q) (sym (+0 w)) p)))) (cong (λ t → shown-of (read k w t)) (sym (notes-alike h q x y a)))
  where
  y  = twin h x
  a  = twin-alike h x
  rs = (k answers-within w) ∷ []

look-counted-is : (h : Keeping) (q k w : Nat) (x : SessionIn h A) → w ≤ q → look-counted h (k answers-within w) x ≡ reply-of (read k w (notes h q x))
look-counted-is {A = A} h q k w x p = first (trans (sym here) (trans (watched-alike h by-quota w P x y a) (trans (Listed.from-notes by-quota quota-fair w q P y p) (trans there (cong (λ t → reply-of (read k w t) ∷ []) (sym (notes-alike h q x y a)))))))
  where
  y = twin h x
  a = twin-alike h x
  P : Plan A
  P = asks (k answers-within w) λ _ → stop
  here : watched-in h by-quota w P x ≡ look-counted h (k answers-within w) x ∷ []
  here = trans (cong (λ m → go (more-counted-in h (k answers-within m) x)) (least-same w)) (by (more-counted-in h (k answers-within w) x))
    where
    go : ReplyIn h A → List (Reply A)
    go (reply-in vs z m) = reply vs (state-in h z) m ∷ []
    by : (m : ReplyIn h A) → go m ≡ told h m ∷ []
    by (reply-in vs z m) = refl
  there : watched-from by-quota w P (trace q y) ≡ reply-of (read k w (trace q y)) ∷ []
  there = cong (λ m → reply-of (read k m (trace q y)) ∷ []) (least-same w)

------------------------------------------------------------------------
-- Notes of q transitions, or of the whole search

Fits : Nat → Trace A → Set
Fits q       ended        = ⊤
Fits zero    going        = ⊤
Fits (suc q) going        = ⊥
Fits zero    (silent _)   = ⊥
Fits zero    (yields _ _) = ⊥
Fits (suc q) (silent t)   = Fits q t
Fits (suc q) (yields _ t) = Fits q t

notes-fit : (h : Keeping) (q : Nat) (x : SessionIn h A) → Fits q (notes h q x)
notes-fit h q x = by (state-in h x) q
  where
  added : (q : Nat) (vs : List _) (t : Trace _) → Fits q t → Fits (suc q) (add vs t)
  added q []       t f = f
  added q (v ∷ vs) t f = f
  by : (st : Status) (q : Nat) → Fits q (notes-if h st q x)
  by exhausted q       = tt
  by cut       zero    = tt
  by cut       (suc q) = added q (fst (more-in h (1 answers-within 1) x)) (notes h q (snd (more-in h (1 answers-within 1) x))) (notes-fit h q (snd (more-in h (1 answers-within 1) x)))

-- Notes for less are the beginning.
notes-shorter : (h : Keeping) (i q : Nat) (x : SessionIn h A) → i ≤ q → up-to i (notes h q x) ≡ notes h i x
notes-shorter h i q x p = trans (cong (up-to i) (notes-alike h q x y a)) (trans (Listed.up-to-is i q y p) (sym (notes-alike h i x y a)))
  where
  y = twin h x
  a = twin-alike h x
