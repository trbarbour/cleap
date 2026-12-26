{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21B: whenever a client puts its search away, and however often, it reads the same
-- pages with the same numbers (`same-pages`). `go-back` gives the very session that a
-- history left (`back-again`), so every later request has the same reply. It makes as many
-- transitions as were saved, no more (`costs`).
module CA21B.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11J.Rounds
open import CA18A.Session using (serve-++)
open import CA19J.Runs using (used-by; spent; +-zero)
open import CA20I.Counting using (Reply; reply; more-counted; uncounted; transitions)
open import CA20I.Exact using (same-reply; same-count)
import CA20J.Checkpoint as J
open import CA21B.Paging

private variable
  A S : Set

private
  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  answersless : (m : List A × Session A) → without-answers m ≡ snd m
  answersless (_ , _) = refl

-- One more request at the end of a history.
module _ (rs : List Request) (r : Request) (x : Session A) where

  then-left : snd (serve (rs ++ r ∷ []) x) ≡ snd (more r (snd (serve rs x)))
  then-left = trans (cong snd (serve-++ rs (r ∷ []) x)) (last (more r (snd (serve rs x))))
    where
    last : (m : List A × Session A) → snd (serve-on [] m) ≡ snd m
    last (_ , _) = refl

spent-++ : (rs qs : List Request) (x : Session A) → spent (rs ++ qs) x ≡ spent rs x + spent qs (snd (serve rs x))
spent-++ []       qs x = refl
spent-++ (r ∷ rs) qs x = trans (cong (used-by r x +_) (trans (spent-++ rs qs (snd (more r x))) (cong (λ y → spent rs (snd (more r x)) + spent qs y) (on (more r x)))))
  (sym (assoc (used-by r x) (spent rs (snd (more r x))) _))
  where
  on : (m : List _ × Session _) → snd (serve rs (snd m)) ≡ snd (serve-on rs m)
  on (_ , _) = refl

------------------------------------------------------------------------
-- What the client would read if it never put anything away, without a word on how it counts

read : List Request → Nat → Session A → List (Page A)
read []       T x = []
read (r ∷ rs) T x = (fst (more r x) , T + used-by r x) ∷ read rs (T + used-by r x) (snd (more r x))

asked : List (Request × After) → List Request
asked []             = []
asked ((r , _) ∷ ps) = r ∷ asked ps

private
  kept : After → Session A → Kept A
  kept hold y = held y
  kept save y = saved

module _ (build : S → Tree A) (first : Nat) (s : S) where

  private
    x₀ = by-rounds first (build s)

  module _ (rs : List Request) where

    -- The very session, from the number alone.
    back-again : go-back build first s (spent rs x₀) ≡ snd (serve rs x₀)
    back-again = trans (answersless (more (spent rs x₀ answers-within spent rs x₀) x₀)) (cong snd (J.restored first (build s) rs))

    -- So every later request, with its number.
    goes-on : (qs : List Request) → serve qs (go-back build first s (spent rs x₀)) ≡ serve qs (snd (serve rs x₀))
    goes-on qs = cong (serve qs) back-again

    -- What the way back costs.
    costs : used-by (spent rs x₀ answers-within spent rs x₀) x₀ ≡ spent rs x₀
    costs = trans (sym (+-zero _)) (J.real first (build s) (spent rs x₀) (J.at-most-all first (build s) rs))

  -- What a client may have after a history.
  data After-history (rs : List Request) : Kept A → Set where
    is-held  : After-history rs (held (snd (serve rs x₀)))
    is-saved : After-history rs saved

  private
    current-is : (rs : List Request) {k : Kept A} → After-history rs k → current build first s (spent rs x₀) k ≡ snd (serve rs x₀)
    current-is rs is-held  = refl
    current-is rs is-saved = back-again rs

    after-is : (rs : List Request) (a : After) → After-history rs (kept a (snd (serve rs x₀)))
    after-is rs hold = is-held
    after-is rs save = is-saved

    one-later : (rs : List Request) (r : Request) → spent (rs ++ r ∷ []) x₀ ≡ spent rs x₀ + used-by r (snd (serve rs x₀))
    one-later rs r = trans (spent-++ rs (r ∷ []) x₀) (cong (spent rs x₀ +_) (+-zero _))

    -- A page, and what the client has then.
    turned : (a : After) (T U : Nat) (ps : List (Request × After)) (m : Reply A) {n : Nat} {b : List A × Session A} {y : Session A}
           → transitions m ≡ n → uncounted m ≡ b → U ≡ T + n → y ≡ snd b
           → turn build first s ps a T m ≡ (fst b , T + n) ∷ pages build first s U (kept a y) ps
    turned hold T .(T + n) ps (reply vs x n) refl refl refl refl = refl
    turned save T .(T + n) ps (reply vs x n) refl refl refl refl = refl

    pages-after : (rs : List Request) {k : Kept A} → After-history rs k → (ps : List (Request × After))
                → pages build first s (spent rs x₀) k ps ≡ read (asked ps) (spent rs x₀) (snd (serve rs x₀))
    pages-after rs     h []             = refl
    pages-after rs {k} h ((r , a) ∷ ps) =
      trans (cong (λ x → turn build first s ps a T (more-counted r x)) (current-is rs h))
        (trans (turned a T (spent rs′ x₀) ps (more-counted r y) (same-count r y) (same-reply r y) (one-later rs r) (then-left rs r x₀))
          (trans (cong ((fst (more r y) , T + used-by r y) ∷_) (pages-after rs′ (after-is rs′ a) ps))
            (cong ((fst (more r y) , T + used-by r y) ∷_) (from (one-later rs r) (then-left rs r x₀)))))
      where
      T = spent rs x₀
      y = snd (serve rs x₀)
      rs′ = rs ++ r ∷ []
      from : {U V : Nat} {x z : Session A} → U ≡ V → x ≡ z → read (asked ps) U x ≡ read (asked ps) V z
      from refl refl = refl

  -- Any choice of when to save, for any requests: the same answers, page by page, and the
  -- same numbers. They don't depend on the choice at all.
  same-pages : (ps : List (Request × After)) → from-start build first s ps ≡ read (asked ps) 0 x₀
  same-pages ps = pages-after [] is-held ps

  ----------------------------------------------------------------------
  -- A number from outside

  private
    session-only : Maybe (List A × Session A) → Maybe (Session A)
    session-only nothing  = nothing
    session-only (just m) = just (snd m)

  -- `read-back` is CA20J's `resume` without its answers.
  is-resume : (T : Nat) → read-back build first s T ≡ session-only (J.resume {first = first} {t = build s} (J.having-spent T))
  is-resume zero    = refl
  is-resume (suc T) with more (T answers-within T) x₀
  ... | vs , x with state-of x
  ...   | exhausted = refl
  ...   | cut with more (1 answers-within 1) x
  ...     | ws , z = refl

  -- So a history's number is taken, with its session, and a number that is larger than the
  -- whole search is refused.
  real-taken : (rs : List Request) → read-back build first s (spent rs x₀) ≡ just (snd (serve rs x₀))
  real-taken rs = trans (is-resume (spent rs x₀)) (cong session-only (J.resumed-history first (build s) rs))

  beyond-refused : (T : Nat) → suc (J.all-of-it first (build s)) ≤ T → read-back build first s T ≡ nothing
  beyond-refused T p = trans (is-resume T) (cong session-only (fst (J.refused-other first (build s) T p)))
