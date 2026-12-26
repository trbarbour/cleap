{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, what holds of the counted requests, for every tree, first limit, store and
-- list of requests:
--
--   `same-reply-in`, `same-replies-in`  answers and session are those of `more-in` and
--                `serve-in`, so all that is proved of them holds (CA21A);
--   `same-numbers`, `same-next`  both stores report the same numbers (CA21A);
--   `adds-up-in`  the numbers of a history and of what follows add up (CA21A);
--   `resumes`    the sum of a history's numbers brings either store to where every later
--                reply and status is the one after that history;
--   `resumes-counting`  and so is every later number, so a client can save again.
module CA11J.RoundsCountedCertified where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11J.Rounds using (Request; _answers-within_; by-rounds; serve)
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified using (replies)
open import CA11J.RoundsCounted
open import CA19J.Runs using (spent; +-zero)
open import CA20J.Checkpoint using (restored; real; at-most-all)
open import CA20K.Readers using (replies-of; held-after)
open import CA20K.Stores using (stored; spent-in; same-count)
open import CA21A.Counting using (serve-counted-in-on)
open import CA21A.Exact public using (same-reply-in; same-replies-in; same-numbers; same-next; adds-up-in)
open import CA21B.Exact using (spent-++)
open import CA21C.Either using (either-way)

private variable
  A : Set

private
  cancel : (a : Nat) {b c : Nat} → a + b ≡ a + c → b ≡ c
  cancel zero    e = e
  cancel (suc a) e = cancel a (cong less e)
    where
    less : Nat → Nat
    less zero    = zero
    less (suc n) = n

  lefts : {h : Keeping} (r : ReplyIn h A) → left-in r ≡ snd (uncounted-in r)
  lefts (reply-in _ _ _) = refl

  left-is : (h : Keeping) (rs : List Request) (x : SessionIn h A) → left-in (serve-counted-in h rs x) ≡ snd (serve-in h rs x)
  left-is h rs x = trans (lefts (serve-counted-in h rs x)) (cong snd (same-replies-in h rs x))

  -- CA20K writes the replies of any reader. For a store they are CA11J's.
  as-replies : (h : Keeping) (first : Nat) (t : Tree A) (rs : List Request) (x : SessionIn h A) → replies-of (stored h first t) rs x ≡ replies h rs x
  as-replies h first t []       x = refl
  as-replies h first t (r ∷ rs) x = cong (outcome (fst (more-in h r x)) (state-in h (snd (more-in h r x))) ∷_) (as-replies h first t rs (snd (more-in h r x)))

  as-served : (h : Keeping) (first : Nat) (t : Tree A) (rs : List Request) (x : SessionIn h A) → held-after (stored h first t) rs x ≡ snd (serve-in h rs x)
  as-served h first t []       x = refl
  as-served h first t (r ∷ rs) x = as-served h first t rs (snd (more-in h r x))

------------------------------------------------------------------------
-- A client saves the sum of its numbers, and a store brings it back

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t

    begin : (h : Keeping) → SessionIn h A
    begin h = by-rounds-in h first t

  -- What is left after a history, and the sum of its numbers.
  left-by : (h : Keeping) → List Request → SessionIn h A
  left-by h rs = left-in (serve-counted-in h rs (begin h))

  number-of : (h : Keeping) → List Request → Nat
  number-of h rs = transitions-in (serve-counted-in h rs (begin h))

  private
    whole : Nat → List Request
    whole T = (T answers-within T) ∷ []

    opaque
      unfolding resume-at

      resume-is : (h : Keeping) (T : Nat) → resume-at h first t T ≡ snd (serve-in h (whole T) (begin h))
      resume-is h T = trans (lefts (more-counted-in h (T answers-within T) (begin h))) (cong snd (same-reply-in h (T answers-within T) (begin h)))

  -- The store h serves the history and counts, and h′ resumes: all four pairs.
  resumes : (h h′ : Keeping) (rs qs : List Request) → replies h′ qs (resume-at h′ first t (number-of h rs)) ≡ replies h qs (left-by h rs)
  resumes h h′ rs qs =
    trans (cong (replies h′ qs) (trans (cong (resume-at h′ first t) (trans (same-numbers first t h rs) (sym (same-count h first t rs)))) (trans (resume-is h′ T) (sym (as-served h′ first t (whole T) (begin h′))))))
      (trans (sym (as-replies h′ first t qs _)) (trans (either-way h h′ first t rs qs)
        (trans (as-replies h first t qs _) (cong (replies h qs) (trans (as-served h first t rs (begin h)) (sym (left-is h rs (begin h))))))))
    where
    T = spent-in h rs (begin h)

  -- The numbers after a history are the list's.
  numbers-after : (h : Keeping) (rs qs : List Request) → transitions-in (serve-counted-in h qs (left-by h rs)) ≡ spent qs (snd (serve rs x₀))
  numbers-after h rs qs = cancel (spent rs x₀) (trans (cong (_+ transitions-in (serve-counted-in h qs (left-by h rs))) (sym (same-numbers first t h rs)))
    (trans (sym (adds-up-in h rs qs (begin h))) (trans (same-numbers first t h (rs ++ qs)) (spent-++ rs qs x₀))))

  resumes-counting : (h h′ : Keeping) (rs qs : List Request)
                   → transitions-in (serve-counted-in h′ qs (resume-at h′ first t (number-of h rs))) ≡ transitions-in (serve-counted-in h qs (left-by h rs))
  resumes-counting h h′ rs qs =
    trans (cong (λ x → transitions-in (serve-counted-in h′ qs x)) (trans (cong (resume-at h′ first t) (same-numbers first t h rs)) (trans (resume-is h′ T) (sym (left-is h′ (whole T) (begin h′))))))
      (trans (numbers-after h′ (whole T) qs) (trans (cong (spent qs) same-session) (sym (numbers-after h rs qs))))
    where
    T = spent rs x₀
    same-session : snd (serve (whole T) x₀) ≡ snd (serve rs x₀)
    same-session = cong snd (restored first t rs)

  -- The way back makes as many transitions as were saved.
  costs : (h h′ : Keeping) (rs : List Request) → transitions-in (more-counted-in h′ (number-of h rs answers-within number-of h rs) (begin h′)) ≡ number-of h rs
  costs h h′ rs = trans (cong (λ T → transitions-in (more-counted-in h′ (T answers-within T) (begin h′))) (same-numbers first t h rs))
    (trans (same-next first t h′ list [] (T answers-within T)) (trans (alone (more-counted-in list (T answers-within T) x₀)) (trans (same-numbers first t list (whole T)) (trans (real first t T (at-most-all first t rs)) (sym (same-numbers first t h rs))))))
    where
    T = spent rs x₀
    alone : (r : ReplyIn list A) → transitions-in r ≡ transitions-in (serve-counted-in-on list [] r)
    alone (reply-in _ _ n) = sym (+-zero n)
