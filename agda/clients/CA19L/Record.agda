{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19L, one private record of finished rounds, and what a caller gets from it. The
-- record belongs to one tree and one limit, by its type. It holds CA18E's round and the
-- questions of the round, each once. A caller that answers them alike gets its own state from
-- the record. Any other caller is searched for. Nothing here decides when a record is made.
module CA19L.Record where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_==_)
open import CA14G.Machine
open import CA14G.Rounds using (Empty)
open import CA16C.Footprint
open import CA16C.Reuse using (test-sound ; once-sound)
open import CA18E.Rebase hiding (at)
open import CA18E.Machine using (first-replayed ; next-replayed ; first-state ; next-state)
open Keep

private variable
  A B : Set

------------------------------------------------------------------------
-- The first round

record Kept (t : Tree A) (n : Nat) : Set where
  constructor kept
  field
    made     : Decisions                                 -- whose round it was; no reader looks at it
    page     : Round A
    needs    : List Need
    page-is  : page ≡ first n made t
    needs-is : needs ≡ once (asks page)
open Kept public

keep : (t : Tree A) (n : Nat) → Decisions → Kept t n
keep {A} t n δ = with-page (first n δ t) refl      -- the round is made once
  where
  with-page : (p : Round A) → p ≡ first n δ t → Kept t n
  with-page p e = kept δ p (once (asks p)) e refl

private
  fits-first : {t : Tree A} {n : Nat} (k : Kept t n) (ε : Decisions) → matches (needs k) ε ≡ true → Matches (asks (first n (made k) t)) ε
  fits-first (kept δ _ _ refl refl) ε e = once-sound _ (test-sound _ ε e)

-- The state after the first round. `q` is a quota for the search on a miss.
serve : {t : Tree A} {n : Nat} → Nat → Kept t n → Decisions → State A
serve {t = t} {n} q k ε = by (matches (needs k) ε)
  where
  by : Bool → State _
  by true  = restored [] ε (page k)
  by false = resume q (start n ε t)

-- On a hit and on a miss it is the state of the caller's own search, if `q` finishes a round.
serve-right : {t : Tree A} {n : Nat} (q : Nat) (k : Kept t n) (ε : Decisions) → Empty (now (resume q (start n ε t))) → serve q k ε ≡ resume q (start n ε t)
serve-right {A} {t} {n} q k ε d = go (matches (needs k) ε) refl
  where
  by : Bool → State A
  by true  = restored [] ε (page k)
  by false = resume q (start n ε t)
  go : (b : Bool) → matches (needs k) ε ≡ b → serve q k ε ≡ resume q (start n ε t)
  go true  e = trans (at-true e) (trans (cong (restored [] ε) (page-is k)) (sym (first-replayed n t (made k) ε (fits-first k ε e) q d)))
    where
    at-true : matches (needs k) ε ≡ true → serve q k ε ≡ restored [] ε (page k)
    at-true e rewrite e = refl
  go false e rewrite e = refl

-- So every later request is answered as by the caller's own search, whatever its quota is.
same-request : {t : Tree A} {n : Nat} (use : State A → B) (q : Nat) (k : Kept t n) (ε : Decisions) → Empty (now (resume q (start n ε t)))
             → use (serve q k ε) ≡ use (resume q (start n ε t))
same-request use q k ε d = cong use (serve-right q k ε d)

-- What a miss stores next can serve that very caller. No second search is needed for it.
miss-recorded : (t : Tree A) (n q : Nat) (ε : Decisions) → Empty (now (resume q (start n ε t))) → restored [] ε (page (keep t n ε)) ≡ resume q (start n ε t)
miss-recorded t n q ε d = sym (first-state n q ε t d)

------------------------------------------------------------------------
-- A record with its limit as a part. A caller may have another limit, and then it misses.

record Any (t : Tree A) : Set where
  constructor any
  field
    limit : Nat
    for-it : Kept t limit
open Any public

same-number : (g h : Nat) → (g == h) ≡ true → g ≡ h
same-number zero    zero    e = refl
same-number zero    (suc h) ()
same-number (suc g) zero    ()
same-number (suc g) (suc h) e = cong suc (same-number g h e)

fits : {t : Tree A} → Any t → Nat → Decisions → Bool
fits (any n k) m ε = (n == m) && matches (needs k) ε

private
  and-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  and-true true  b e = refl , e
  and-true false b ()

-- What the measured program does: a hit reads the record, and a miss searches or records.
hit-right : {t : Tree A} (q : Nat) (r : Any t) (m : Nat) (ε : Decisions) → fits r m ε ≡ true → Empty (now (resume q (start m ε t)))
          → restored [] ε (page (for-it r)) ≡ resume q (start m ε t)
hit-right {t = t} q (any n k) m ε e d = at (same-number n m (fst both-true)) k (snd both-true) d
  where
  both-true = and-true (n == m) (matches (needs k) ε) e
  at : {m : Nat} → n ≡ m → (k : Kept t n) → matches (needs k) ε ≡ true → Empty (now (resume q (start m ε t))) → restored [] ε (page k) ≡ resume q (start m ε t)
  at refl k e d = trans (cong (restored [] ε) (page-is k)) (sym (first-replayed n t (made k) ε (fits-first k ε e) q d))

------------------------------------------------------------------------
-- The history: two rounds, with the step between their limits. The second page is used only
-- for a caller that took the same step and answers the questions of BOTH rounds alike.

record History (t : Tree A) (n g : Nat) : Set where
  constructor history
  field
    begun     : Kept t n
    page₂     : Round A
    needs₂    : List Need
    page₂-is  : page₂ ≡ next g (made begun) (owed n [] (made begun) t)
    needs₂-is : needs₂ ≡ once (asks page₂)
open History public

keep-both : (t : Tree A) (n g : Nat) → Decisions → History t n g
keep-both {A} t n g δ = with-first (keep t n δ)
  where
  with-second : (k : Kept t n) (p : Round A) → p ≡ next g (made k) (owed n [] (made k) t) → History t n g
  with-second k p e = history k p (once (asks p)) e refl
  with-first : Kept t n → History t n g
  with-first k@(kept δ p _ e _) = with-second k (next g δ (owing p)) (cong (λ r → next g δ (owing r)) e)

-- The state after the second round, whose step is `h`. The last case but one keeps the first
-- page if only that one fits.
serve-both : {t : Tree A} {n g : Nat} → Nat → History t n g → (h : Nat) → Decisions → State A
serve-both {A} {g = g} q k h ε = by (matches (needs (begun k)) ε && ((g == h) && matches (needs₂ k) ε))
  module Serve-both where
  by : Bool → State A
  by true  = restored (onto (given-by (page (begun k))) []) ε (page₂ k)
  by false = resume q (raise h (serve q (begun k) ε))

serve-both-right : {t : Tree A} {n g : Nat} (q : Nat) (k : History t n g) (h : Nat) (ε : Decisions)
                 → Empty (now (resume q (start n ε t))) → Empty (now (resume q (raise h (resume q (start n ε t)))))
                 → serve-both q k h ε ≡ resume q (raise h (resume q (start n ε t)))
serve-both-right {A} {t} {n} {g} q k h ε d d₂ = go _ refl
  where
  open Serve-both q k h ε
  go : (b : Bool) → (matches (needs (begun k)) ε && ((g == h) && matches (needs₂ k) ε)) ≡ b → by b ≡ resume q (raise h (resume q (start n ε t)))
  go false e = cong (λ σ → resume q (raise h σ)) (serve-right q (begun k) ε d)
  go true  e = fitting (same-number g h (fst (and-true (g == h) _ (snd parts)))) k (fst parts) (snd (and-true (g == h) _ (snd parts))) d₂
    where
    parts = and-true (matches (needs (begun k)) ε) _ e
    fitting : {h : Nat} → g ≡ h → (k : History t n g) → matches (needs (begun k)) ε ≡ true → matches (needs₂ k) ε ≡ true → Empty (now (resume q (raise h (resume q (start n ε t)))))
         → restored (onto (given-by (page (begun k))) []) ε (page₂ k) ≡ resume q (raise h (resume q (start n ε t)))
    fitting refl (history (kept δ _ _ refl refl) _ _ refl refl) e₁ e₂ d₂ =
      sym (next-replayed n t δ ε (once-sound _ (test-sound _ ε e₁)) g q q (once-sound _ (test-sound _ ε e₂)) d d₂)
