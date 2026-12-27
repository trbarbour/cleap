{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30K, closed cases with results written by hand, and wrong ways refuted. The two
-- requests are CA29I's: `six` has three keys and the results 0, 2, 2, 5, 6 and 7, and `two`
-- has one key and the results 10 and 11.
module CA30K.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Runtime using (_≤_)
open import CA14C.Program using (map)
open import CA27G.Controls using (value)
open import CA28Q.Bounded using (Bounded ; request)
open import CA29I.Controls using (Word ; new ; new-shared ; new-cold ; gave ; done ; no ; word ; six ; two ; cold-forks ; its-words ; hot-prefix ; reuse)
open import CA29I.Within using (held-in)
import CA29I.Controls as Each
open import CA30K.Pool

------------------------------------------------------------------------
-- 1. What is shown of a history

words : Policy → (slots budget : Nat) → List (Command Nat) → List Word
words p s b cs = map (λ r → word (fst r)) (history p cs (empty s b))

-- The charge after each command
charges : Policy → (slots budget : Nat) → List (Command Nat) → List Nat
charges p s b cs = map (λ r → charge (Pool.sessions (snd r))) (history p cs (empty s b))

behind : Policy → List (Command Nat) → Pool Nat → Pool Nat
behind p []       P = P
behind p (c ∷ cs) P = behind p cs (snd (told p c P))

-- Each session at the end: its name, its entry, and how many places it has
at-the-end : Policy → (slots budget : Nat) → List (Command Nat) → List (Nat × (Maybe Nat × Nat))
at-the-end p s b cs = map (λ T → name-of T , (Tagged.entry T , charge-of T)) (Pool.sessions (behind p cs (empty s b)))

------------------------------------------------------------------------
-- 2. One hot prefix. All forks share the three places, and room for three is enough. CA29I
-- charges the same sessions twelve, so with nine it began the last one without places.

hot : (words keep-all 9 3 hot-prefix ≡ new 0 ∷ gave (just 0) ∷ new-shared 1 ∷ new-shared 2 ∷ new-shared 3 ∷ gave (just 0) ∷ [])
    × (charges keep-all 9 3 hot-prefix ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
    × (at-the-end keep-all 9 3 hot-prefix ≡ (3 , just 0 , 3) ∷ (0 , just 0 , 3) ∷ (2 , just 0 , 3) ∷ (1 , just 0 , 3) ∷ [])
    × (Each.held keep-all 9 12 hot-prefix ≡ 0 ∷ 3 ∷ 6 ∷ 9 ∷ 12 ∷ 12 ∷ [])
hot = refl , refl , refl , refl

-- Slots are counted for themselves, and references too.
counted-apart : (words keep-all 2 3 hot-prefix ≡ new 0 ∷ gave (just 0) ∷ new-shared 1 ∷ no no-slot ∷ no no-slot ∷ no no-session ∷ [])
              × (references (Pool.sessions (behind keep-all hot-prefix (empty 9 3))) ≡ 4)
              × (references (Pool.sessions (behind keep-all (open-new six ∷ fork 0 ∷ []) (empty 9 3))) ≡ 0)
counted-apart = refl , refl , refl

------------------------------------------------------------------------
-- 3. Cold forks make an entry each, as many as there is room for. The replies are the same.

many-cold : (words keep-all 4 6 cold-forks ≡ its-words) × (words oldest-first 4 6 cold-forks ≡ its-words)
          × (at-the-end keep-all 4 6 cold-forks ≡ (3 , nothing , 0) ∷ (2 , nothing , 0) ∷ (1 , just 1 , 3) ∷ (0 , just 0 , 3) ∷ [])
          × (at-the-end oldest-first 4 6 cold-forks ≡ (3 , just 3 , 3) ∷ (2 , just 2 , 3) ∷ (1 , nothing , 0) ∷ (0 , nothing , 0) ∷ [])
many-cold = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. Two sessions share an entry, and one goes on to number 5, which needs two more places.
-- It gets a new entry with five, and the other one keeps the old one with three. With room for
-- seven the number is answered and not kept. A session alone replaces its entry.

one-goes-on : List (Command Nat)
one-goes-on = open-new six ∷ lookup 0 0 ∷ fork 0 ∷ lookup 1 5 ∷ []

replaced : (charges keep-all 2 8 one-goes-on ≡ 0 ∷ 3 ∷ 3 ∷ 8 ∷ [])
         × (at-the-end keep-all 2 8 one-goes-on ≡ (1 , just 1 , 5) ∷ (0 , just 0 , 3) ∷ [])
         × (words keep-all 2 7 one-goes-on ≡ new 0 ∷ gave (just 0) ∷ new-shared 1 ∷ gave (just 7) ∷ [])
         × (at-the-end keep-all 2 7 one-goes-on ≡ (1 , just 0 , 3) ∷ (0 , just 0 , 3) ∷ [])
         × (at-the-end keep-all 2 5 (open-new six ∷ lookup 0 0 ∷ lookup 0 5 ∷ []) ≡ (0 , just 1 , 5) ∷ [])
replaced = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 5. The last release gives the places back, and not an earlier one.

last-release : charges keep-all 3 3 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ fork 1 ∷ release 0 ∷ release 2 ∷ release 1 ∷ open-new two ∷ lookup 3 1 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 0 ∷ 1 ∷ []
last-release = refl

-- An entry that is given up is given up by all sessions that refer to it.
given-up-by-all : at-the-end oldest-first 3 3 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ open-new two ∷ lookup 2 1 ∷ []) ≡ (2 , just 1 , 1) ∷ (1 , nothing , 0) ∷ (0 , nothing , 0) ∷ []
given-up-by-all = refl

------------------------------------------------------------------------
-- 6. To clear a part can raise the charge: the other session keeps the whole entry with five
-- places, and the smaller one with three is new. If there is no room for it, this session has
-- no places. A session that is alone gets room by it.

clear-a-part : List (Command Nat)
clear-a-part = open-new six ∷ lookup 0 0 ∷ lookup 0 5 ∷ fork 0 ∷ clear 1 (true ∷ []) ∷ lookup 1 0 ∷ []

cleared-dearer : (charges keep-all 2 8 clear-a-part ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 8 ∷ 8 ∷ [])
               × (charges keep-all 2 7 clear-a-part ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 5 ∷ 5 ∷ [])
               × (words keep-all 2 7 clear-a-part ≡ words keep-all 2 8 clear-a-part)
               × (charges keep-all 2 7 (open-new six ∷ lookup 0 0 ∷ lookup 0 5 ∷ clear 0 (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 5 ∷ 3 ∷ [])
cleared-dearer = refl , refl , refl , refl

-- CA29I's history with a release before each reuse
as-in-CA29I : (words keep-all 2 3 reuse ≡ new 0 ∷ gave (just 0) ∷ new-shared 1 ∷ done ∷ gave (just 0) ∷ no no-session ∷ new 2 ∷ gave (just 11) ∷ [])
            × (charges keep-all 2 3 reuse ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
            × (charges oldest-first 2 4 reuse ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 4 ∷ [])
as-in-CA29I = refl , refl , refl

------------------------------------------------------------------------
-- 7. Wrong: a session writes its longer index into the entry that it shares. The identity
-- then means two things. By identities five places are charged, and eight are held.

shared-by-two : Pool Nat
shared-by-two = behind keep-all (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ []) (empty 2 8)

written-into : Nat → Pool Nat → Pool Nat
written-into k (pool s b x i [])                          = pool s b x i []
written-into k (pool s b x i (tagged (live n q S) e ∷ Ts)) = pool s b x i (tagged (live n q (snd (request (limited 9 S) k))) e ∷ Ts)

-- How many places the sessions have that are asked under an identity
under : Nat → Pool Nat → List Nat
under i P = go (Pool.sessions P)
  where
  go : List (Tagged Nat) → List Nat
  go []       = []
  go (T ∷ Ts) = by (is i (Tagged.entry T))
    where
    by : Bool → List Nat
    by true  = charge-of T ∷ go Ts
    by false = go Ts

two-meanings : (under 0 (written-into 5 shared-by-two) ≡ 5 ∷ 3 ∷ []) × (charge (Pool.sessions (written-into 5 shared-by-two)) ≡ 3)
             × (charge (Pool.sessions (snd (told keep-all (lookup 1 5) shared-by-two))) ≡ 8)
two-meanings = refl , refl , refl

not-mutated : (under 0 (snd (told keep-all (lookup 1 5) shared-by-two)) ≡ 3 ∷ []) × (under 1 (snd (told keep-all (lookup 1 5) shared-by-two)) ≡ 5 ∷ [])
not-mutated = refl , refl

------------------------------------------------------------------------
-- 8. Wrong: an identity is given again. While somebody has it, two entries are charged as one.
-- After the last release, an old identity finds an entry of another request.

given-again : Pool Nat → Pool Nat
given-again (pool s b x i Ts) = pool s b x (i - 1) Ts

with-six : Pool Nat
with-six = behind keep-all (open-new six ∷ lookup 0 0 ∷ []) (empty 2 3)

-- `six` has three places, and `two` one more. The budget is three, and it isn't noticed.
charged-as-one : (held-in (map Tagged.on (Pool.sessions (behind keep-all (open-new two ∷ lookup 1 1 ∷ []) (pool 2 4 1 0 (Pool.sessions with-six))))) ≡ 4)
               × (charge (Pool.sessions (behind keep-all (open-new two ∷ lookup 1 1 ∷ []) (pool 2 4 1 0 (Pool.sessions with-six)))) ≡ 3)
               × (charge (Pool.sessions (behind keep-all (open-new two ∷ lookup 1 1 ∷ []) (pool 2 4 1 1 (Pool.sessions with-six)))) ≡ 4)
charged-as-one = refl , refl , refl

-- What the first session with this identity says to number 1
asked-by-identity : Nat → Pool Nat → Maybe (Maybe Nat)
asked-by-identity i P = go (Pool.sessions P)
  where
  go : List (Tagged Nat) → Maybe (Maybe Nat)
  go []       = nothing
  go (T@(tagged (live n q S) e) ∷ Ts) = by (is i e)
    where
    by : Bool → Maybe (Maybe Nat)
    by true  = just (value (fst (request S 1)))
    by false = go Ts

all-gone : Pool Nat
all-gone = behind keep-all (release 0 ∷ []) with-six

stale : (asked-by-identity 0 with-six ≡ just (just 2)) × (asked-by-identity 0 all-gone ≡ nothing)
      × (asked-by-identity 0 (behind keep-all (open-new two ∷ lookup 1 0 ∷ []) (given-again all-gone)) ≡ just (just 11))
      × (asked-by-identity 0 (behind keep-all (open-new two ∷ lookup 1 0 ∷ []) all-gone) ≡ nothing)
stale = refl , refl , refl , refl

------------------------------------------------------------------------
-- 9. Edges: no slot, no budget, names that nobody has, a policy that clears all each time

all-of-them : Policy
all-of-them b n cs = map fst cs

edges : (words keep-all 0 9 (open-new six ∷ lookup 0 0 ∷ []) ≡ no no-slot ∷ no no-session ∷ [])
      × (words oldest-first 2 0 (open-new six ∷ lookup 0 3 ∷ fork 0 ∷ lookup 1 6 ∷ clear 0 [] ∷ clear 7 [] ∷ release 7 ∷ fork 7 ∷ []) ≡ new 0 ∷ gave (just 5) ∷ new-shared 1 ∷ gave nothing ∷ done ∷ no no-session ∷ no no-session ∷ no no-session ∷ [])
      × (words all-of-them 4 6 cold-forks ≡ its-words)
      × (charges all-of-them 4 6 cold-forks ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 6 ∷ 3 ∷ 6 ∷ [])
edges = refl , refl , refl , refl
