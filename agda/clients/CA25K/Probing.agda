{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25K, what runs: a caller has two snapshots of saved searches, and each probe asks
-- one of them, always from the same place. It wants the least budget that tells them apart.
-- There are two kinds of reply:
--
--   Shown   the answers and whether the search is over then;
--   Reply   the same, and how many transitions were made.
--
-- `by-pages` looks at the pages for 0, 1, ... q transitions. `by-answers` asks for the
-- first answer within q, the first two within q, and so on. CA25K.Right shows that both
-- find what `apart` reads from the notes, and CA25K.Needed that not many fewer probes do.
module CA25K.Probing where

open import Kics.Base
open import Kics.Bag using (cong; Dec; yes; no; Discrete)
open import Kics.Runtime
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; more-in; state-in)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; more-counted-in)
open import CA23C.Trace using (Trace; ended; going; silent; yields; Shown; Reply; reply; least)

private variable
  A O R : Set

data Side : Set where
  one other : Side

------------------------------------------------------------------------
-- One probe of a snapshot. The session that the request leaves is dropped, and the next
-- probe begins with the same one again.

look : (h : Keeping) → Request → SessionIn h A → Shown A
look h r x = shown (more-in h r x)
  where
  shown : List _ × SessionIn h _ → Shown _
  shown (vs , y) = vs , state-in h y

told : (h : Keeping) → ReplyIn h A → Reply A
told h (reply-in vs y m) = reply vs (state-in h y) m

look-counted : (h : Keeping) → Request → SessionIn h A → Reply A
look-counted h r x = told h (more-counted-in h r x)

------------------------------------------------------------------------
-- Callers. Each probe may depend on all replies so far. O is what a reply shows.

data Caller (O R : Set) : Set where
  done  : R → Caller O R
  probe : Side → Request → (O → Caller O R) → Caller O R

-- What the two snapshots reply.
Views : Set → Set
Views O = Side → Request → O

result : Views O → Caller O R → R
result see (done r)         = r
result see (probe s r next) = result see (next (see s r))

asked : Views O → Caller O R → List (Side × Request)
asked see (done r)         = []
asked see (probe s r next) = (s , r) ∷ asked see (next (see s r))

length : List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- Two sessions, each of a store of its own.
views : {A : Set} (h h′ : Keeping) → SessionIn h A → SessionIn h′ A → Views (Shown A)
views h h′ x y one   r = look h r x
views h h′ x y other r = look h′ r y

views-counted : {A : Set} (h h′ : Keeping) → SessionIn h A → SessionIn h′ A → Views (Reply A)
views-counted h h′ x y one   r = look-counted h r x
views-counted h h′ x y other r = look-counted h′ r y

-- The same probe of both.
probe-both : Request → (O → O → Caller O R) → Caller O R
probe-both r next = probe one r λ a → probe other r λ b → next a b

------------------------------------------------------------------------
-- Equal replies

statuses : Discrete Status
statuses exhausted exhausted = yes refl
statuses cut       cut       = yes refl
statuses exhausted cut       = no λ ()
statuses cut       exhausted = no λ ()

counts : Discrete Nat
counts zero    zero    = yes refl
counts zero    (suc n) = no λ ()
counts (suc m) zero    = no λ ()
counts (suc m) (suc n) with counts m n
... | yes e = yes (cong suc e)
... | no d  = no λ e → d (cong (λ { zero → zero ; (suc k) → k }) e)

pairs : {B C : Set} → Discrete B → Discrete C → Discrete (B × C)
pairs d e (a , b) (a′ , b′) with d a a′ | e b b′
... | yes refl | yes refl = yes refl
... | no n     | _        = no λ q → n (cong fst q)
... | yes _    | no n     = no λ q → n (cong snd q)

lists : Discrete A → Discrete (List A)
lists d []       []       = yes refl
lists d []       (w ∷ ws) = no λ ()
lists d (v ∷ vs) []       = no λ ()
lists d (v ∷ vs) (w ∷ ws) with d v w | lists d vs ws
... | yes refl | yes refl = yes refl
... | no n     | _        = no λ e → n (cong (λ { [] → v ; (x ∷ _) → x }) e)
... | yes _    | no n     = no λ e → n (cong (λ { [] → vs ; (_ ∷ xs) → xs }) e)

shown-same : Discrete A → Discrete (Shown A)
shown-same d = pairs (lists d) statuses

reply-same : Discrete A → Discrete (Reply A)
reply-same d (reply vs s m) (reply ws t n) with pairs (shown-same d) counts ((vs , s) , m) ((ws , t) , n)
... | yes e = yes (cong (λ s → reply (fst (fst s)) (snd (fst s)) (snd s)) e)
... | no ne = no λ e → ne (cong (λ r → (Reply.answers r , Reply.status r) , Reply.cost r) e)

------------------------------------------------------------------------
-- The two callers

module _ (d : Discrete A) where

  -- The pages for b, b + 1, ..., n of them, until two differ.
  pages : (n b : Nat) → Caller (Shown A) (Maybe Nat)
  pages-if : (n b : Nat) {P : Set} → Dec P → Caller (Shown A) (Maybe Nat)
  pages zero    b = done nothing
  pages (suc n) b = probe-both (b answers-within b) λ v w → pages-if n b (shown-same d v w)
  pages-if n b (yes _) = pages n (suc b)
  pages-if n b (no _)  = done (just b)

  by-pages : (q : Nat) → Caller (Shown A) (Maybe Nat)
  by-pages q = pages (suc q) zero

  -- Were there fewer than k?
  fewer : Nat → List A → Bool
  fewer zero    vs       = false
  fewer (suc k) []       = true
  fewer (suc k) (_ ∷ vs) = fewer k vs

  -- The first k answers within q, for k, k + 1, ..., at most n such probes. They end when two
  -- replies differ, or there are no k answers.
  firsts : (n k q : Nat) → Caller (Reply A) (Maybe Nat)
  firsts-if : (n k q : Nat) (v w : Reply A) {P : Set} → Dec P → Caller (Reply A) (Maybe Nat)
  firsts-on : (n k q : Nat) → Bool → Caller (Reply A) (Maybe Nat)
  firsts zero    k q = done nothing
  firsts (suc n) k q = probe-both (k answers-within q) λ v w → firsts-if n k q v w (reply-same d v w)
  firsts-if n k q v w (no _)  = done (just (least (Reply.cost v) (Reply.cost w)))
  firsts-if n k q v w (yes _) = firsts-on n k q (fewer k (Reply.answers v))
  firsts-on n k q true  = done nothing
  firsts-on n k q false = firsts n (suc k) q

  by-answers : (q : Nat) → Caller (Reply A) (Maybe Nat)
  by-answers q = firsts (suc q) 1 q

  ----------------------------------------------------------------------
  -- The specification: the first place where two notes of q transitions differ. The status
  -- before any transition is place 0.

  one-later : Maybe Nat → Maybe Nat
  one-later (just j) = just (suc j)
  one-later nothing  = nothing

  apart : Trace A → Trace A → Maybe Nat
  apart ended        ended        = nothing
  apart going        going        = nothing
  apart (silent t)   (silent u)   = one-later (apart t u)
  apart (yields v t) (yields w u) with d v w
  ... | yes _ = one-later (apart t u)
  ... | no _  = just 1
  apart (silent _)   (yields _ _) = just 1
  apart (yields _ _) (silent _)   = just 1
  apart _            _            = just 0
