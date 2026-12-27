{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28S, the bound for searches from their beginning, when a reply has its cost. For
-- n = m + 1 there is one search with n answers within q = 1 + (n + n) transitions, and:
--
--   `Right-near`  a caller finds the first difference, or that there is none, for this search
--                 against itself, and against its n + 1 changes on either side;
--   `needed`      then it makes at least n + 1 probes of each side, on the search against
--                 itself. It may choose each request by all replies so far;
--   `no-more`       CA25K's `by-answers` is right on all pairs, and makes just n + 1 there.
--
-- That holds for both forms of the last change. With `goes-on` all searches have just n
-- answers. So a caller that knows this number beforehand needs n + 1 as well.
module CA28S.Needed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; Discrete; Dec; yes; no)
open import Kics.Runtime
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA19J.Runs using (≤-antisym)
open import CA23C.Trace hiding (told)
open import CA24C.Observed using (notes)
open import CA25K.Probing
open import CA25K.Reading
open import CA25K.Costs using (number-on; firsts-each)
open import CA25K.Right using (answers-find; no-place-same; how-many)
open import CA27J.Fresh using (fresh; fresh-shows)
open import CA27J.Words using (Word; as-notes; answers-in)
open import CA28S.Pairs
open import CA28S.Unseen

private variable
  A : Set

-- What is asked of a caller for two sessions and q transitions: CA24C's least budget that
-- shows a difference, or `nothing` (CA25K.Right).
Right : Discrete A → (h h′ : Keeping) → Nat → SessionIn h A → SessionIn h′ A → Caller (Reply A) (Maybe Nat) → Set
Right d h h′ q x y P = result (views-counted h h′ x y) P ≡ apart d (notes h q x) (notes h′ q y)

module _ {A : Set} (d : Discrete A) where

  apart-self : (t : Trace A) → apart d t t ≡ nothing
  apart-self ended      = refl
  apart-self going      = refl
  apart-self (silent t) = cong (one-later d) (apart-self t)
  apart-self (yields v t) with d v v
  ... | yes _ = cong (one-later d) (apart-self t)
  ... | no n  = ⊥-elim (n refl)

module _ {A : Set} (d : Discrete A) (v : A) (m : Nat) where

  private
    n = suc m
    q = horizon v m

  start : (h : Keeping) → SessionIn h A
  start h = fresh h (steady v m) (steady-long v m) (steady-fine v m)

  start-changed : (h : Keeping) → End → Nat → SessionIn h A
  start-changed h e i = fresh h (changed v e i m) (changed-long v e i m) (changed-fine v e i m)

  -- The notes and the replies of these searches, by their words.
  private
    steady-shows : (h : Keeping) (w : Nat) → notes h w (start h) ≡ up-to w (as-notes (nothing ∷ steady v m))
    steady-shows h = fresh-shows h (steady v m) (steady-long v m) (steady-fine v m)
    changed-shows : (h : Keeping) (e : End) (i w : Nat) → notes h w (start-changed h e i) ≡ up-to w (as-notes (nothing ∷ changed v e i m))
    changed-shows h e i = fresh-shows h (changed v e i m) (changed-long v e i m) (changed-fine v e i m)

    reply-by : (h : Keeping) (p : Word A) (x : SessionIn h A) → ((w : Nat) → notes h w x ≡ up-to w (as-notes p)) → (r : Request) → look-counted h r x ≡ replied v p r
    reply-by h p x s (k answers-within w) = trans (look-counted-is h w k w x (≤-refl w)) (cong (λ t → reply-of (read k w t)) (s w))

    steady-replies : (h : Keeping) (r : Request) → look-counted h r (start h) ≡ replied v (nothing ∷ steady v m) r
    steady-replies h = reply-by h (nothing ∷ steady v m) (start h) (steady-shows h)
    changed-replies : (h : Keeping) (e : End) (i : Nat) (r : Request) → look-counted h r (start-changed h e i) ≡ replied v (nothing ∷ changed v e i m) r
    changed-replies h e i = reply-by h (nothing ∷ changed v e i m) (start-changed h e i) (changed-shows h e i)

  -- One request shows one change at most.
  same-reply : (h : Keeping) (e : End) (i : Nat) → suc i ≤ suc n → (r : Request) → (shows-change v m r ≡ just i → ⊥) → look-counted h r (start-changed h e i) ≡ look-counted h r (start h)
  same-reply h e i l r o = trans (changed-replies h e i r) (trans (replies-alike v e m i r l o) (sym (steady-replies h r)))

  -- And each change is a difference.
  differs : (h h′ : Keeping) (e : End) (i : Nat) → suc i ≤ suc n → notes h q (start-changed h e i) ≡ notes h′ q (start h′) → ⊥
  differs h h′ e i l s = changed-differs v e m i l (trans (sym (changed-shows h e i q)) (trans s (steady-shows h′ q)))

  module _ (h h′ : Keeping) where

    see : Views (Reply A)
    see = views-counted h h′ (start h) (start h′)

    see-changed : Side → End → Nat → Views (Reply A)
    see-changed one   e i = views-counted h h′ (start-changed h e i) (start h′)
    see-changed other e i = views-counted h h′ (start h) (start-changed h′ e i)

    Right-changed : Side → End → Nat → Caller (Reply A) (Maybe Nat) → Set
    Right-changed one   e i = Right d h h′ q (start-changed h e i) (start h′)
    Right-changed other e i = Right d h h′ q (start h) (start-changed h′ e i)

    -- What it finds is a budget, and `nothing` for the search against itself.
    record Right-near (s : Side) (e : End) (P : Caller (Reply A) (Maybe Nat)) : Set where
      field
        by-itself : Right d h h′ q (start h) (start h′) P
        near      : (i : Nat) → suc i ≤ suc n → Right-changed s e i P

    none-here : apart d (notes h q (start h)) (notes h′ q (start h′)) ≡ nothing
    none-here = trans (cong (λ t → apart d t (notes h′ q (start h′))) (trans (steady-shows h q) (sym (steady-shows h′ q)))) (apart-self d (notes h′ q (start h′)))

    private
      a-change : (s : Side) (e : End) (i : Nat) → suc i ≤ suc n → Changed (shows-change v m) s i see (see-changed s e i)
      a-change one   e i l = record { here = same-reply h e i l ; elsewhere = λ { one o r → ⊥-elim (o refl) ; other o r → refl } }
      a-change other e i l = record { here = same-reply h′ e i l ; elsewhere = λ { one o r → refl ; other o r → ⊥-elim (o refl) } }

      not-none : (s : Side) (e : End) (i : Nat) → suc i ≤ suc n → (P : Caller (Reply A) (Maybe Nat)) → Right-changed s e i P → result (see-changed s e i) P ≡ nothing → ⊥
      not-none one   e i l P r z = differs h h′ e i l (no-place-same d h h′ (start-changed h e i) (start h′) q (trans (sym r) z))
      not-none other e i l P r z = differs h′ h e i l (sym (no-place-same d h h′ (start h) (start-changed h′ e i) q (trans (sym r) z)))

    -- With fewer probes of side s a change there goes unseen, all requests are the same, and
    -- so is the result.
    missed : (s : Side) (e : End) (P : Caller (Reply A) (Maybe Nat))
           → (Σ Nat λ i → (suc i ≤ suc n) × ((asked (see-changed s e i) P ≡ asked see P) × (result (see-changed s e i) P ≡ result see P)))
           ⊎ (suc n ≤ number-on s (asked see P))
    missed s e P with misses-here (shows-change v m) (suc n) s see P
    ... | inl (i , (l , f)) = inl (i , (l , f (see-changed s e i) (a-change s e i l)))
    ... | inr l             = inr l

    needed : (s : Side) (e : End) (P : Caller (Reply A) (Maybe Nat)) → Right-near s e P → suc n ≤ number-on s (asked see P)
    needed s e P r = by (missed s e P)
      where
      open Right-near r
      by : (Σ Nat λ i → (suc i ≤ suc n) × ((asked (see-changed s e i) P ≡ asked see P) × (result (see-changed s e i) P ≡ result see P))) ⊎ (suc n ≤ number-on s (asked see P))
         → suc n ≤ number-on s (asked see P)
      by (inl (i , (l , (_ , z)))) = ⊥-elim (not-none s e i l P (near i l) (trans z (trans by-itself none-here)))
      by (inr l)                   = l

    ----------------------------------------------------------------------
    -- CA25K's caller makes no more

    answers-here : how-many d (notes h q (start h)) ≡ n
    answers-here = trans (cong (how-many d) (steady-shows h q)) (by m)
      where
      by : (m : Nat) → how-many d (up-to (horizon v m) (as-notes (nothing ∷ steady v m))) ≡ suc m
      by zero    = refl
      by (suc m) = cong suc (by m)

    by-answers-right : (s : Side) (e : End) → Right-near s e (by-answers d q)
    by-answers-right one   e = record { by-itself = answers-find d h h′ _ _ q ; near = λ i l → answers-find d h h′ (start-changed h e i) (start h′) q }
    by-answers-right other e = record { by-itself = answers-find d h h′ _ _ q ; near = λ i l → answers-find d h h′ (start h) (start-changed h′ e i) q }

    no-more : (s : Side) → number-on s (asked see (by-answers d q)) ≡ suc n
    no-more s = ≤-antisym _ _ (subst (λ a → number-on s (asked see (by-answers d q)) ≤ suc a) answers-here (firsts-each d h h′ (start h) (start h′) q s))
                            (needed s goes-on (by-answers d q) (by-answers-right s goes-on))
