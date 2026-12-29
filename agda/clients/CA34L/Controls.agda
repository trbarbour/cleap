{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34L, closed cases with results written by hand, and wrong ways refuted.
module CA34L.Controls where

open import Kics.Base
open import Kics.Runtime using (choice ; ret)
open import CA14C.Program using (map)
open import CA20C.Controls using (x ; y)
open import CA29I.Controls using (Word ; word)
open import CA30K.Pool using (Question ; question ; Command ; open-new ; fork ; lookup ; clear)
open import CA31L.Common using (Member)
open import CA32L.Controls using (_then_)
open import CA33L.Controls using (two-share ; both-sides)
open import CA33S.Controls using (After ; after) renaming (costs to by-ways ; said to said-by-ways ; left-over to wishes-by-ways)
open import CA33S.Wished
open import CA34L.Kept using (has-place ; without-part)
open import CA34L.Tidy

------------------------------------------------------------------------
-- 1. What is shown of a history

costs : (slots budget : Nat) → List (Command Nat) → List Nat
costs s b cs = map (λ r → Ledger.charged (snd r)) (tidy cs (nobody-asks s b) no-entries)

said : (slots budget : Nat) → List (Command Nat) → List Word
said s b cs = map (λ r → word (fst (fst r))) (tidy cs (nobody-asks s b) no-entries)

as-asked : (slots budget : Nat) → List (Command Nat) → List (Command Nat)
as-asked s b cs = written cs (nobody-asks s b) no-entries

-- What each command walks
walks : (slots budget : Nat) → List (Command Nat) → List Nat
walks s b cs = go cs (nobody-asks s b) no-entries
  where
  go : List (Command Nat) → Heeding Nat → Ledger → List Nat
  go []       V L = []
  go (c ∷ cs) V L = by (tidy-step c V L)
    where
    by : Said Nat → List Nat
    by ((_ , V′) , L′) = walk-of c V ∷ go cs V′ L′

------------------------------------------------------------------------
-- 2. One place with two names

-- No path draws the first of the two keys. Number 0 reads a place for each of them, and the
-- second one stands below both bits of the first.
idle : Question Nat
idle = question 2 (y , (x , tt)) 2 [] (choice x (ret 10) (ret 11))

-- One session gives up what lies below 0, and the other what lies below 1. That is one place.
-- CA33S's rule calls the two parts apart, and keeps it. In normal form it goes.
two-names : List (Command Nat)
two-names = open-new idle ∷ lookup 0 0 ∷ fork 0 ∷ clear 0 (false ∷ []) ∷ clear 1 (true ∷ []) ∷ []

freed : (costs 2 9 two-names ≡ 0 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ []) × (by-ways 2 9 two-names ≡ 0 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ [])
      × (as-asked 2 9 two-names ≡ open-new idle ∷ lookup 0 0 ∷ fork 0 ∷ clear 0 (false ∷ []) ∷ clear 1 (false ∷ []) ∷ [])
freed = refl , refl , refl

-- Both sessions still get every answer, and it is what CA33S's pool tells.
lookups-kept : said 2 9 (two-names then lookup 0 3 ∷ lookup 1 0 ∷ []) ≡ said-by-ways 2 9 (two-names then lookup 0 3 ∷ lookup 1 0 ∷ [])
lookups-kept = refl

-- The neighbour: a path draws the first key, so the two parts are two parts. All five places
-- stay, by both rules.
two-parts : List (Command Nat)
two-parts = both-sides then clear 0 (false ∷ []) ∷ clear 1 (true ∷ []) ∷ []

truly-apart : (costs 2 9 two-parts ≡ by-ways 2 9 two-parts) × (costs 2 9 two-parts ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 5 ∷ 5 ∷ [])
truly-apart = refl , refl

------------------------------------------------------------------------
-- 3. A version is replaced

-- Number 5 lies on the side 1 of the first key, so the side 0 isn't read. A way that leads into
-- it stops there. Once number 0 has read that side, the same way leads on.
near far : List (Command Nat)
near = two-share
far  = two-share then lookup 1 0 ∷ []

normal-now : (cs : List (Command Nat)) → List Bool → List Bool
normal-now cs bs = go (find (Named.sessions (Grouped.pool (Heeding.state (fst (after 2 9 cs))))) (path 0))
  where
  go : Maybe (Member Nat) → List Bool
  go r = normal-for r bs

stops-then-leads : (normal-now near (false ∷ true ∷ []) ≡ false ∷ false ∷ []) × (normal-now far (false ∷ true ∷ []) ≡ false ∷ true ∷ [])
stops-then-leads = refl , refl

-- The wish ends with its version, and the next one is written for the new index. Here session 0
-- asks before and after the lookup of its sibling.
asked-again : (as-asked 2 9 (near then clear 0 (false ∷ true ∷ []) ∷ lookup 1 0 ∷ clear 0 (false ∷ true ∷ []) ∷ [])
                ≡ near then clear 0 (false ∷ false ∷ []) ∷ lookup 1 0 ∷ clear 0 (false ∷ true ∷ []) ∷ [])
            × (wishes-by-ways 2 9 (near then clear 0 (false ∷ false ∷ []) ∷ lookup 1 0 ∷ []) ≡ [])
asked-again = refl , refl

------------------------------------------------------------------------
-- 4. Where it costs more than it saves

-- The sibling keeps the index, so nothing can go. Each clear walks down to its part all the
-- same if its way is worked out at once, and the charge is CA33S's.
in-vain : List (Command Nat)
in-vain = both-sides then clear 0 (true ∷ true ∷ []) ∷ clear 0 (true ∷ false ∷ []) ∷ clear 0 (true ∷ true ∷ []) ∷ []

walked-for-nothing : (walks 2 9 in-vain ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 2 ∷ 2 ∷ []) × (costs 2 9 in-vain ≡ by-ways 2 9 in-vain) × (as-asked 2 9 in-vain ≡ in-vain)
walked-for-nothing = refl , refl , refl

------------------------------------------------------------------------
-- 5. Wrong ways to write a way. Each has the counterpart that is right.

-- The other session asks for `bs`, once session 0's wish is written down as `as`. So many
-- places are left. Session 1 asks for what `bs` says and for no more.
left-if : (cs : List (Command Nat)) (as bs : List Bool) → Nat
left-if cs as bs = go (after 2 9 (cs then clear 0 as ∷ clear 1 bs ∷ []))
  where
  go : After → Nat
  go (_ , L) = Ledger.charged L

-- Wrong: 0 at every key, though a path has drawn it. Session 1 gives up the side 1 and still
-- needs the side 0, whose places go.
at-drawn-keys : (left-if both-sides (false ∷ []) (normal-now both-sides (true ∷ [])) ≡ 5) × (left-if both-sides (false ∷ []) (false ∷ []) ≡ 3)
at-drawn-keys = refl , refl

-- Wrong: the form from before the version was replaced. Session 0 asks for what lies below 0, 1,
-- and session 1 for all that lies below 0. The old form leads to the place below 0, 0, which
-- session 0 still needs. In the new form nothing goes, since nothing below 0, 1 was read.
old-form new-form : List Bool
old-form = normal-now near (false ∷ true ∷ [])
new-form = normal-now far (false ∷ true ∷ [])

after-replacement : (left-if far new-form (false ∷ []) ≡ 5) × (left-if far old-form (false ∷ []) ≡ 4)
after-replacement = refl , refl

-- The place below 0, 0 is there, and session 0 doesn't give it up.
kept-by : List Bool → Maybe Bool
kept-by bs = go (find (Named.sessions (Grouped.pool (Heeding.state (fst (after 2 9 far))))) (path 0))
  where
  go : Maybe (Member Nat) → Maybe Bool
  go nothing  = nothing
  go (just M) = just (has-place (without-part bs M) (false ∷ false ∷ []))

still-needed : (kept-by (false ∷ true ∷ []) ≡ just true) × (kept-by old-form ≡ just false)
still-needed = refl , refl
