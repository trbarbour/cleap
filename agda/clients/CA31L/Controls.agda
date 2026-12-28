{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31L, closed cases with results written by hand, and wrong ways refuted. The requests
-- are CA29I's: `six` has three keys and the results 0, 2, 2, 5, 6 and 7, and `two` has one
-- key and the results 10 and 11. `alike` has the results 10 and 12.
module CA31L.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; choice ; ret)
open import CA14C.Program using (map)
open import CA27G.Controls using (value)
open import CA20C.Controls using (x ; xyz)
open import CA25F.Controls using (gaps)
open import CA28Q.Bounded using (Bounded ; bounded-by ; request ; adding)
open import CA29I.Controls using (Word ; new ; new-shared ; gave ; done ; no ; word ; six ; two ; cold-forks ; its-words ; hot-prefix)
open import CA30K.Controls using (one-goes-on ; clear-a-part)
open import CA30K.Pool using (Question ; question ; Live ; live ; Tagged ; tagged ; charge ; charge-of ; Command ; open-new ; fork ; lookup ; release ; clear ; no-slot ; no-session ; keep-all ; limited)
import CA30K.Controls as One
open import CA31L.Common

------------------------------------------------------------------------
-- 1. What is shown of a history

words : (slots budget : Nat) → List (Command Nat) → List Word
words s b cs = map (λ r → word (fst r)) (history cs (none-yet s b))

charges : (slots budget : Nat) → List (Command Nat) → List Nat
charges s b cs = map (λ r → charge (bare (Commons.members (snd r)))) (history cs (none-yet s b))

behind : List (Command Nat) → Commons Nat → Commons Nat
behind []       P = P
behind (c ∷ cs) P = behind cs (snd (told c P))

-- Each session: its name, its family, its entry, and how many places it has
shown : Commons Nat → List (Nat × (Nat × (Maybe Nat × Nat)))
shown P = map (λ M → called M , (Member.family M , (entry-of M , charge-of (Member.session M)))) (Commons.members P)

at-the-end : (slots budget : Nat) → List (Command Nat) → List (Nat × (Nat × (Maybe Nat × Nat)))
at-the-end s b cs = shown (behind cs (none-yet s b))

------------------------------------------------------------------------
-- 2. Cold forks. The first number is worked out once, for all four. CA30K makes an entry for
-- each one that asks, and has no room for the third.

cold-family : (words 4 6 cold-forks ≡ its-words)
            × (charges 4 6 cold-forks ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ [])
            × (at-the-end 4 6 cold-forks ≡ (3 , 0 , just 1 , 5) ∷ (2 , 0 , just 1 , 5) ∷ (1 , 0 , just 1 , 5) ∷ (0 , 0 , just 1 , 5) ∷ [])
            × (One.charges keep-all 4 6 cold-forks ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 6 ∷ 6 ∷ 6 ∷ [])
cold-family = refl , refl , refl , refl

-- A hot prefix, and one session that goes on. The other one gets the longer index too, so
-- the old one is charged no longer: five places instead of eight.
goes-on : (charges 2 8 one-goes-on ≡ 0 ∷ 3 ∷ 3 ∷ 5 ∷ []) × (at-the-end 2 5 one-goes-on ≡ (1 , 0 , just 1 , 5) ∷ (0 , 0 , just 1 , 5) ∷ [])
        × (One.charges keep-all 2 8 one-goes-on ≡ 0 ∷ 3 ∷ 3 ∷ 8 ∷ [])
        × (words 2 4 one-goes-on ≡ new 0 ∷ gave (just 0) ∷ new-shared 1 ∷ gave (just 7) ∷ []) × (charges 2 4 one-goes-on ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ [])
goes-on = refl , refl , refl , refl , refl

-- A fork of a fork is of the same family, also when the first session is gone.
descendants : at-the-end 3 5 (open-new six ∷ fork 0 ∷ fork 1 ∷ release 0 ∷ lookup 2 0 ∷ []) ≡ (2 , 0 , just 0 , 3) ∷ (1 , 0 , just 0 , 3) ∷ []
descendants = refl

------------------------------------------------------------------------
-- 3. The same request, opened twice. The two are families of their own, and both are charged.

opened-twice : List (Command Nat)
opened-twice = open-new six ∷ open-new six ∷ lookup 0 0 ∷ lookup 1 0 ∷ []

apart : (words 2 6 opened-twice ≡ new 0 ∷ new 1 ∷ gave (just 0) ∷ gave (just 0) ∷ []) × (charges 2 6 opened-twice ≡ 0 ∷ 0 ∷ 3 ∷ 6 ∷ [])
      × (at-the-end 2 6 opened-twice ≡ (1 , 1 , just 1 , 3) ∷ (0 , 0 , just 0 , 3) ∷ [])
apart = refl , refl , refl

------------------------------------------------------------------------
-- 4. A member that cleared a part has an index of its own from then on. If it grows, the
-- others keep theirs, and both are charged.

parts-ways : List (Command Nat)
parts-ways = open-new six ∷ lookup 0 5 ∷ fork 0 ∷ clear 1 [] ∷ lookup 1 0 ∷ []

both-kept : (charges 2 9 parts-ways ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 6 ∷ []) × (at-the-end 2 9 parts-ways ≡ (1 , 0 , just 2 , 3) ∷ (0 , 0 , just 0 , 3) ∷ [])
          × (charges 2 5 parts-ways ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ []) × (words 2 5 parts-ways ≡ words 2 9 parts-ways)
both-kept = refl , refl , refl , refl

------------------------------------------------------------------------
-- 5. Two extensions of one index, for numbers 0 and 5 of `six`. Neither serves for the other:
-- each needs two more places for the other's number. The first one, asked number 5 too, has
-- five places and needs none for either. Both together have six.

start-six : Bounded Nat 3
start-six = bounded-by 9 3 xyz 3 [] gaps

with-0 with-5 rebuilt-of-both : Bounded Nat 3
with-0          = snd (request start-six 0)
with-5          = snd (request start-six 5)
rebuilt-of-both = snd (request with-0 5)

needs-for : Bounded Nat 3 → Nat × Nat
needs-for S = adding (Bounded.index S) 0 , adding (Bounded.index S) 5

conflict : (needs-for with-0 ≡ (0 , 2)) × (needs-for with-5 ≡ (2 , 0)) × (needs-for rebuilt-of-both ≡ (0 , 0))
         × (map Bounded.used (with-0 ∷ with-5 ∷ rebuilt-of-both ∷ []) ≡ 3 ∷ 3 ∷ 5 ∷ [])
conflict = refl , refl , refl , refl

------------------------------------------------------------------------
-- 6. Wrong: two sessions are taken for one family because their answers were the same so far.
-- `two` and `alike` both say 10 first. With the index of `two`, `alike` then says 11.

alike : Question Nat
alike = question 1 (x , tt) 1 [] (choice x (ret 10) (ret 12))

both-asked : Commons Nat
both-asked = behind (open-new two ∷ open-new alike ∷ lookup 1 0 ∷ lookup 0 0 ∷ []) (none-yet 2 9)

-- The first session's index and family for all
taken-for-kin : Commons Nat → Commons Nat
taken-for-kin (commons s b x i [])                                            = commons s b x i []
taken-for-kin (commons s b x i (M@(member (tagged (live n q S) e) f) ∷ Ms)) = commons s b x i (M ∷ map (λ U → member (tagged (live (called U) q S) e) f) Ms)

says : Command Nat → Commons Nat → Word
says c P = word (fst (told c P))

same-so-far : (words 2 9 (open-new two ∷ open-new alike ∷ lookup 1 0 ∷ lookup 0 0 ∷ []) ≡ new 0 ∷ new 1 ∷ gave (just 10) ∷ gave (just 10) ∷ [])
            × (says (lookup 1 1) both-asked ≡ gave (just 12)) × (says (lookup 1 1) (taken-for-kin both-asked) ≡ gave (just 11))
            × (says (lookup 1 0) (taken-for-kin both-asked) ≡ gave (just 10))
same-so-far = refl , refl , refl , refl

-- Wrong: the old index is taken for given up, though a member that cleared has another one
-- and the others still refer to it. The budget is five, and six places are held.
forgets-others : Commons Nat → Commons Nat
forgets-others (commons s b y i (M@(member T f) ∷ Ms)) = snd (looked-up-as s b y i 0 (growth 3 0 0 b) (M , Ms))
forgets-others P                                       = P

cleared-apart : Commons Nat
cleared-apart = behind (open-new six ∷ lookup 0 5 ∷ fork 0 ∷ clear 1 [] ∷ []) (none-yet 2 5)

forgotten : (charge (bare (Commons.members (forgets-others cleared-apart))) ≡ 6)
          × (charge (bare (Commons.members (behind parts-ways (none-yet 2 5)))) ≡ 3)
forgotten = refl , refl

-- Edges: no slot, no budget, names that nobody has
edges : (words 0 9 (open-new six ∷ lookup 0 0 ∷ []) ≡ no no-slot ∷ no no-session ∷ [])
      × (words 2 0 (open-new six ∷ lookup 0 3 ∷ fork 0 ∷ lookup 1 6 ∷ clear 0 [] ∷ clear 7 [] ∷ release 7 ∷ fork 7 ∷ []) ≡ new 0 ∷ gave (just 5) ∷ new-shared 1 ∷ gave nothing ∷ done ∷ no no-session ∷ no no-session ∷ no no-session ∷ [])
      × (charges 3 0 (open-new six ∷ lookup 0 3 ∷ fork 0 ∷ lookup 1 0 ∷ []) ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])
edges = refl , refl , refl
