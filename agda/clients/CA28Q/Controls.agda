{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28Q, closed cases with results written by hand, and wrong uses refuted.
module CA28Q.Controls where

open import Kics.Base
open import Kics.Bag using (cong ; subst)
open import Kics.Runtime using (ret ; choice ; _≤_)
open import CA13D.Arithmetic using (never)
open import CA14C.Program using (map)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; xyz ; again)
open import CA21G.Controls using (wide)
open import CA22G.Exact using (mapped)
open import CA24L.Controls using (xy ; second-first)
open import CA25F.Controls using (gaps)
open import CA25F.Select using (selected)
open import CA27G.Controls using (value ; second-late)
open import CA27G.Index using (Amount ; held-by ; session ; split ; read ; ready ; seat ; opened ; ask)
open import CA28Q.Bounded
open import CA28Q.Forks

private variable
  A : Set
  m : Nat

------------------------------------------------------------------------
-- 1. CA25F's example: three keys, six successes with the results 0, 2, 2, 5, 6 and 7. After x
-- the sides draw y and z in opposite orders.

at-limit : Nat → Bounded Nat 3
at-limit l = bounded-by l 3 xyz 3 [] gaps

-- What a caller sees: results, and the places of each session behind a step
seen : Forks → Bounded A m → List (Maybe A)
seen F S = map value (replies F S)

used-by : Forks → Bounded A m → List Nat
used-by F S = map Bounded.used (sessions F S)

backwards : Forks
backwards = line (number 5 ∷ number 3 ∷ number 3 ∷ number 1000 ∷ number 0 ∷ [])

its-results : List (Maybe Nat)
its-results = just 7 ∷ just 5 ∷ just 5 ∷ nothing ∷ just 0 ∷ []

-- With no room, room for one number, for five places, and for all
any-limit : (seen backwards (at-limit 0) ≡ its-results) × (seen backwards (at-limit 3) ≡ its-results)
          × (seen backwards (at-limit 5) ≡ its-results) × (seen backwards (at-limit 9) ≡ its-results)
any-limit = refl , refl , refl , refl

-- With room for five, number 0 no longer fits: it would add two places to four.
places-kept : (used-by backwards (at-limit 0) ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) × (used-by backwards (at-limit 3) ≡ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
            × (used-by backwards (at-limit 5) ≡ 3 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ []) × (used-by backwards (at-limit 9) ≡ 3 ∷ 4 ∷ 4 ∷ 4 ∷ 6 ∷ [])
places-kept = refl , refl , refl , refl

-- The side x = true is dropped after two numbers, and one of its numbers is asked again.
-- Then everything is dropped. The replies don't notice.
with-drops : Forks
with-drops = line (number 0 ∷ number 5 ∷ drop (true ∷ []) ∷ number 5 ∷ drop [] ∷ number 1 ∷ [])

dropped-parts : (seen with-drops (at-limit 9) ≡ just 0 ∷ just 7 ∷ just 7 ∷ just 2 ∷ [])
              × (used-by with-drops (at-limit 9) ≡ 3 ∷ 5 ∷ 3 ∷ 5 ∷ 0 ∷ 3 ∷ [])
dropped-parts = refl , refl

-- Two lines from the session after number 0. One drops what the other goes on with.
forked : Forks
forked = number 0 then (drop [] then line (number 4 ∷ []) beside line (number 4 ∷ number 0 ∷ [])) beside none

branches : (seen forked (at-limit 9) ≡ just 0 ∷ just 6 ∷ just 6 ∷ just 0 ∷ []) × (used-by forked (at-limit 9) ≡ 3 ∷ 0 ∷ 3 ∷ 5 ∷ 5 ∷ [])
branches = refl , refl

------------------------------------------------------------------------
-- 2. A cold fan, a warm one, and numbers past the end

-- Ten sessions from a new one: thirty places, and all of them are made.
cold : (logical (sessions (fan 10 (number 0) none) (at-limit 9)) ≡ 30) × (built (fan 10 (number 0) none) (at-limit 9) ≡ 30)
cold = refl , refl

-- The number once, and then the ten: thirty-three are counted, and three are made.
warm : (logical (sessions (number 0 then fan 10 (number 0) none beside none) (at-limit 9)) ≡ 33)
     × (built (number 0 then fan 10 (number 0) none beside none) (at-limit 9) ≡ 3)
warm = refl , refl

-- 6 is the first number past the end, though the request has 8 rows. Nothing is read for it.
past : Forks
past = line (number 6 ∷ number 7 ∷ number 6 ∷ number 1000 ∷ [])

outside : (used-by past (at-limit 9) ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) × (seen past (at-limit 9) ≡ nothing ∷ nothing ∷ nothing ∷ nothing ∷ []) × (built past (at-limit 9) ≡ 0)
outside = refl , refl , refl

-- CA27G's index reads places for the same numbers, and they stay.
without-check : Amount.places (held-by (snd (ask (snd (ask (opened 3 xyz 3 [] gaps) 6)) 1000))) ≡ 3
without-check = refl

------------------------------------------------------------------------
-- 3. A key requested twice, one decided before, little fuel, no coverage, and no key

repeated : seen (line (number 3 ∷ number 0 ∷ number 2 ∷ number 4 ∷ [])) (bounded-by 1 3 (y , x , y , tt) 1 [] (tree again))
         ≡ map (λ k → value (selected 3 (y , x , y , tt) 1 [] (tree again) k)) (3 ∷ 0 ∷ 2 ∷ 4 ∷ [])
repeated = refl

preset : seen (line (number 3 ∷ number 2 ∷ number 0 ∷ [])) (bounded-by 2 3 xyz 2 ((x , true) ∷ []) gaps) ≡ nothing ∷ just 7 ∷ just 5 ∷ []
preset = refl

stopped : seen (line (number 2 ∷ number 1 ∷ [])) (bounded-by 9 3 xyz 2 [] gaps) ≡ nothing ∷ just 2 ∷ []
stopped = refl

-- The request leaves y out, so each row is there twice. The count is right for this too.
uncovered : seen (line (number 4 ∷ number 3 ∷ number 0 ∷ [])) (bounded-by 9 1 (x , tt) 1 [] second-first) ≡ nothing ∷ just 2 ∷ just 1 ∷ []
uncovered = refl

no-key : (seen (line (number 0 ∷ number 1 ∷ [])) (bounded-by 0 0 tt 0 [] (ret 7)) ≡ just 7 ∷ nothing ∷ []) × (used-by (line (number 0 ∷ [])) (bounded-by 0 0 tt 0 [] (ret 7)) ≡ 0 ∷ [])
no-key = refl , refl

-- 64 keys and room for 63 places: every number is answered, and nothing is kept.
wide-request : (seen (line (number 18446744073709551615 ∷ number 18446744073709551616 ∷ [])) (bounded-by 63 64 (wide 64 0) 0 [] (ret 7)) ≡ just 7 ∷ nothing ∷ [])
             × (used-by (line (number 18446744073709551615 ∷ number 0 ∷ [])) (bounded-by 63 64 (wide 64 0) 0 [] (ret 7)) ≡ 0 ∷ 0 ∷ [])
             × (used-by (line (number 18446744073709551615 ∷ number 0 ∷ [])) (bounded-by 64 64 (wide 64 0) 0 [] (ret 7)) ≡ 64 ∷ 64 ∷ [])
wide-request = refl , refl , refl

------------------------------------------------------------------------
-- 4. Wrong: the limit of a session as one for the tree. One key is enough.

one-key : Bounded Nat 1
one-key = bounded-by 1 1 (x , tt) 1 [] (choice x (ret 0) (ret 1))

fan-of-one : (k : Nat) → logical (sessions (fan k (number 0) none) one-key) ≡ k
fan-of-one zero    = refl
fan-of-one (suc k) = cong suc (fan-of-one k)

for-the-tree : (n : Nat) → ((F : Forks) → logical (sessions F one-key) ≤ n) → ⊥
for-the-tree n h = never n (subst (_≤ n) (fan-of-one (suc n)) (h (fan (suc n) (number 0) none)))

-- On a line it is right.
for-a-line : used-by (line (number 0 ∷ number 1 ∷ number 0 ∷ [])) one-key ≡ 1 ∷ 1 ∷ 1 ∷ []
for-a-line = refl

------------------------------------------------------------------------
-- 5. Wrong: a dropped side gets all paths again, not only its own.

careless : Bounded Nat 2 → Bounded Nat 2
careless (bounded l cs s u (session ws δ (true , fs) (read (split n a b)))) = bounded l cs s u (session ws δ (true , fs) (read (split n a (seat 1 fs (ready cs)))))
careless S = S

late : Bounded Nat 2
late = bounded-by 9 2 xy 2 [] second-late

Careless-right : Set
Careless-right = (k : Nat) → fst (request (careless (snd (request late 0))) k) ≡ selected 2 xy 2 [] second-late k
not-careless : Careless-right → ⊥
not-careless h with h 2
... | ()

-- The same drop as `evict` makes it, and the careless one for a number on the other side
careful : (fst (request (evict (true ∷ []) (snd (request late 0))) 2) ≡ selected 2 xy 2 [] second-late 2)
        × (fst (request (careless (snd (request late 0))) 1) ≡ selected 2 xy 2 [] second-late 1)
careful = refl , refl
