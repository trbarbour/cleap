{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28S, the words. A search from its beginning gives no answer, and then n = m + 1 times
-- the answer v and none. It is over after 1 + (n + n) transitions. There are n + 1 ways to
-- change it, and each is the word of a search too:
--
--   i < n   the i-th answer comes one transition later;
--   i = n   the last transition is another (`End`): it gives one more answer, or it gives
--           none and isn't the last. In the second case there are n answers, as before.
--
-- `shows-change` is the one change that a request shows, if any: all other changes leave the
-- whole reply as it is, with its cost and status (`replies-alike`).
module CA28S.Pairs where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA11J.Rounds using (Request; _answers-within_)
open import CA23C.Trace hiding (told)
open import CA25K.Probing using (length)
open import CA25K.Reading using (reply-of)
open import CA27J.Words

data End : Set where
  one-answer-more goes-on : End

module _ {A : Set} (v : A) where

  -- What follows the first transition. m + 1 answers.
  steady : Nat → Word A
  steady zero    = just v ∷ nothing ∷ []
  steady (suc m) = just v ∷ nothing ∷ steady m

  ending : End → Word A
  ending one-answer-more = just v ∷ []
  ending goes-on         = nothing ∷ nothing ∷ []

  changed : End → Nat → Nat → Word A
  changed e zero    zero    = nothing ∷ just v ∷ []
  changed e zero    (suc m) = nothing ∷ just v ∷ steady m
  changed e (suc i) zero    = just v ∷ ending e
  changed e (suc i) (suc m) = just v ∷ nothing ∷ changed e i m

  ----------------------------------------------------------------------
  -- All are words of searches (CA27J.Fresh)

  steady-long : (m : Nat) → 2 ≤ length (steady m)
  steady-long zero    = tt
  steady-long (suc m) = tt

  changed-long : (e : End) (i m : Nat) → 2 ≤ length (changed e i m)
  changed-long e               zero    zero    = tt
  changed-long e               zero    (suc m) = tt
  changed-long one-answer-more (suc i) zero    = tt
  changed-long goes-on         (suc i) zero    = tt
  changed-long e               (suc i) (suc m) = tt

  steady-fine : (m : Nat) → Fine 2 (steady m)
  steady-fine zero    = tt
  steady-fine (suc m) = steady-fine m

  changed-fine : (e : End) (i m : Nat) → Fine 2 (changed e i m)
  changed-fine e               zero    zero    = tt
  changed-fine e               zero    (suc m) = steady-fine m
  changed-fine one-answer-more (suc i) zero    = tt
  changed-fine goes-on         (suc i) zero    = tt
  changed-fine e               (suc i) (suc m) = changed-fine e i m

  ----------------------------------------------------------------------
  -- How many answers there are

  steady-answers : (m : Nat) → answers-in (steady m) ≡ suc m
  steady-answers zero    = refl
  steady-answers (suc m) = cong suc (steady-answers m)

  -- With `goes-on` no change adds an answer or takes one away.
  as-many-answers : (i m : Nat) → answers-in (changed goes-on i m) ≡ suc m
  as-many-answers zero    zero    = refl
  as-many-answers zero    (suc m) = cong suc (steady-answers m)
  as-many-answers (suc i) zero    = refl
  as-many-answers (suc i) (suc m) = cong suc (as-many-answers i m)

  one-more-answer : (m : Nat) → answers-in (changed one-answer-more (suc m) m) ≡ suc (suc m)
  one-more-answer zero    = refl
  one-more-answer (suc m) = cong suc (one-more-answer m)

  ----------------------------------------------------------------------
  -- A request shows one change at most. After the first transition:

  later-one : Maybe Nat → Maybe Nat
  later-one nothing  = nothing
  later-one (just i) = just (suc i)

  shows-after : (m k w : Nat) → Maybe Nat
  shows-after m       zero          w             = nothing
  shows-after m       (suc k)       zero          = nothing
  shows-after m       (suc k)       (suc zero)    = just 0
  shows-after m       (suc zero)    (suc (suc w)) = just 0
  shows-after zero    (suc (suc k)) (suc (suc w)) = just 1
  shows-after (suc m) (suc (suc k)) (suc (suc w)) = later-one (shows-after m (suc k) w)

  shows-change : Nat → Request → Maybe Nat
  shows-change m (k answers-within zero)  = nothing
  shows-change m (k answers-within suc w) = shows-after m k w

  -- The reply that CA24C and CA25K read from the notes of a search with this word.
  replied : Word A → Request → Reply A
  replied p (k answers-within w) = reply-of (read k w (up-to w (as-notes p)))

  private
    two-more one-later : Reply A → Reply A
    two-more (reply vs s m)  = reply (v ∷ vs) s (suc (suc m))
    one-later (reply vs s m) = reply vs s (suc m)

    alike-after : (e : End) (m i k w : Nat) → suc i ≤ suc (suc m) → (shows-after m k w ≡ just i → ⊥)
                → replied (changed e i m) (k answers-within w) ≡ replied (steady m) (k answers-within w)
    alike-after e zero    zero    zero          zero          l n = refl
    alike-after e zero    zero    zero          (suc zero)    l n = refl
    alike-after e zero    zero    zero          (suc (suc w)) l n = refl
    alike-after e zero    zero    (suc k)       zero          l n = refl
    alike-after e zero    zero    (suc k)       (suc zero)    l n = ⊥-elim (n refl)
    alike-after e zero    zero    (suc zero)    (suc (suc w)) l n = ⊥-elim (n refl)
    alike-after e zero    zero    (suc (suc k)) (suc (suc zero))    l n = refl
    alike-after e zero    zero    (suc (suc k)) (suc (suc (suc w))) l n = refl
    alike-after e (suc m) zero    zero          zero          l n = refl
    alike-after e (suc m) zero    zero          (suc zero)    l n = refl
    alike-after e (suc m) zero    zero          (suc (suc w)) l n = refl
    alike-after e (suc m) zero    (suc k)       zero          l n = refl
    alike-after e (suc m) zero    (suc k)       (suc zero)    l n = ⊥-elim (n refl)
    alike-after e (suc m) zero    (suc zero)    (suc (suc w)) l n = ⊥-elim (n refl)
    alike-after e (suc m) zero    (suc (suc k)) (suc (suc w)) l n = refl
    alike-after one-answer-more zero (suc zero) zero          zero       l n = refl
    alike-after one-answer-more zero (suc zero) zero          (suc w)    l n = refl
    alike-after one-answer-more zero (suc zero) (suc k)       zero       l n = refl
    alike-after one-answer-more zero (suc zero) (suc zero)    (suc zero) l n = refl
    alike-after one-answer-more zero (suc zero) (suc (suc k)) (suc zero) l n = refl
    alike-after one-answer-more zero (suc zero) (suc zero)    (suc (suc w)) l n = refl
    alike-after one-answer-more zero (suc zero) (suc (suc k)) (suc (suc w)) l n = ⊥-elim (n refl)
    alike-after goes-on zero (suc zero) zero          zero       l n = refl
    alike-after goes-on zero (suc zero) zero          (suc w)    l n = refl
    alike-after goes-on zero (suc zero) (suc k)       zero       l n = refl
    alike-after goes-on zero (suc zero) (suc zero)    (suc zero) l n = refl
    alike-after goes-on zero (suc zero) (suc (suc k)) (suc zero) l n = refl
    alike-after goes-on zero (suc zero) (suc zero)    (suc (suc w)) l n = refl
    alike-after goes-on zero (suc zero) (suc (suc k)) (suc (suc w)) l n = ⊥-elim (n refl)
    alike-after e (suc m) (suc i) zero          zero          l n = refl
    alike-after e (suc m) (suc i) zero          (suc w)       l n = refl
    alike-after e (suc m) (suc i) (suc k)       zero          l n = refl
    alike-after e (suc m) (suc i) (suc zero)    (suc zero)    l n = refl
    alike-after e (suc m) (suc i) (suc (suc k)) (suc zero)    l n = refl
    alike-after e (suc m) (suc i) (suc zero)    (suc (suc w)) l n = refl
    alike-after e (suc m) (suc i) (suc (suc k)) (suc (suc w)) l n = cong two-more (alike-after e m i (suc k) w l λ q → n (cong later-one q))

  replies-alike : (e : End) (m i : Nat) (r : Request) → suc i ≤ suc (suc m) → (shows-change m r ≡ just i → ⊥)
                → replied (nothing ∷ changed e i m) r ≡ replied (nothing ∷ steady m) r
  replies-alike e m i (zero answers-within zero)     l n = refl
  replies-alike e m i (suc k answers-within zero)    l n = refl
  replies-alike e m i (zero answers-within suc w)    l n = refl
  replies-alike e m i (suc k answers-within suc w)   l n = cong one-later (alike-after e m i (suc k) w l n)

  ----------------------------------------------------------------------
  -- Each change is a difference within q = 1 + (n + n) transitions

  horizon : Nat → Nat
  horizon m = suc (twice m)
    where
    twice : Nat → Nat
    twice zero    = 2
    twice (suc m) = suc (suc (twice m))

  private
    behind : Trace A → Trace A
    behind (silent t)   = t
    behind (yields _ t) = t
    behind t            = t

    silent≢yields : {t u : Trace A} → silent t ≡ yields v u → ⊥
    silent≢yields ()
    going≢ended : going {A} ≡ ended → ⊥
    going≢ended ()

  changed-differs : (e : End) (m i : Nat) → suc i ≤ suc (suc m) → up-to (horizon m) (as-notes (nothing ∷ changed e i m)) ≡ up-to (horizon m) (as-notes (nothing ∷ steady m)) → ⊥
  changed-differs e               zero    zero       l q = silent≢yields (cong behind q)
  changed-differs one-answer-more zero    (suc zero) l q = silent≢yields (sym′ (cong behind (cong behind q)))
    where
    sym′ : {t u : Trace A} → t ≡ u → u ≡ t
    sym′ refl = refl
  changed-differs goes-on         zero    (suc zero) l q = going≢ended (cong behind (cong behind (cong behind q)))
  changed-differs e               (suc m) zero       l q = silent≢yields (cong behind q)
  changed-differs e               (suc m) (suc i)    l q = changed-differs e m i l (cong behind (cong behind q))
