{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33L, closed cases with results written by hand, and wrong ways refuted. The requests
-- are CA29I's: `six` has three keys, and `two` has one. An index of `six` that has answered
-- number 5 has three places: the first one, and two on its second side.
module CA33L.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA29I.Controls using (Word ; new ; new-shared ; gave ; done ; no ; word ; six ; two)
open import CA30K.Pool using (charge ; Command ; open-new ; fork ; lookup ; release ; clear ; no-session)
open import CA31L.Controls using (shown ; words ; charges ; parts-ways)
open import CA32L.Controls using (charged ; too-early ; in-time ; _then_)
open import CA32L.Thrift using (thrifty)
open import CA33L.Wishes

------------------------------------------------------------------------
-- 1. What is shown of a history

said : (slots budget : Nat) → List (Command Nat) → List Word
said s b cs = map (λ r → word (fst r)) (steps cs (no-wishes s b))

-- The charge after each command, with wishes and as in CA32L
costs : (slots budget : Nat) → List (Command Nat) → List Nat
costs s b cs = map (λ r → charge (bare (Commons.members (Wishing.pool (snd r))))) (steps cs (no-wishes s b))

thrift : (slots budget : Nat) → List (Command Nat) → List Nat
thrift s b cs = charged s b (map thrifty cs)

after : List (Command Nat) → Wishing Nat → Wishing Nat
after []       W = W
after (c ∷ cs) W = after cs (snd (step c W))

-- Each session at the end: its name, its family, its entry, and how many places it has
left-with : (slots budget : Nat) → List (Command Nat) → List (Nat × (Nat × (Maybe Nat × Nat)))
left-with s b cs = shown (Wishing.pool (after cs (no-wishes s b)))

still-wished : (slots budget : Nat) → List (Command Nat) → List Wish
still-wished s b cs = Wishing.wishes (after cs (no-wishes s b))

------------------------------------------------------------------------
-- 2. The clear that came too early for CA32L is made when the sibling goes.

early : (costs 2 3 too-early ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 0 ∷ 1 ∷ []) × (thrift 2 3 too-early ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
      × (charges 2 3 too-early ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 0 ∷ 1 ∷ []) × (said 2 3 too-early ≡ words 2 3 too-early) × (costs 2 3 in-time ≡ costs 2 3 too-early)
early = refl , refl , refl , refl , refl

-- Two sessions with one index of three places
two-share : List (Command Nat)
two-share = open-new six ∷ lookup 0 5 ∷ fork 0 ∷ []

-- Three sessions ask one after the other, each for itself. The last one frees all. In CA32L
-- nothing is ever given back.
one-by-one : (costs 3 9 (two-share then fork 0 ∷ clear 0 [] ∷ clear 1 [] ∷ clear 2 [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ [])
           × (thrift 3 9 (two-share then fork 0 ∷ clear 0 [] ∷ clear 1 [] ∷ clear 2 [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
           × (left-with 3 9 (two-share then fork 0 ∷ clear 0 [] ∷ clear 1 [] ∷ clear 2 [] ∷ []) ≡ (2 , 0 , just 1 , 0) ∷ (1 , 0 , just 1 , 0) ∷ (0 , 0 , just 1 , 0) ∷ [])
one-by-one = refl , refl , refl

-- A part only. CA31L's clears make a copy for each session, so they charge more.
one-part : (costs 2 9 (two-share then clear 0 (true ∷ []) ∷ clear 1 (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 1 ∷ [])
         × (charges 2 9 (two-share then clear 0 (true ∷ []) ∷ clear 1 (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 4 ∷ 2 ∷ [])
one-part = refl , refl

------------------------------------------------------------------------
-- 3. Wishes that end

-- The session looks up again before the sibling goes. Its places stay. Without that lookup they go.
used-first : (costs 2 9 (two-share then clear 1 [] ∷ lookup 1 5 ∷ release 0 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
           × (still-wished 2 9 (two-share then clear 1 [] ∷ lookup 1 5 ∷ []) ≡ [])
           × (costs 2 9 (two-share then clear 1 [] ∷ lookup 0 5 ∷ release 0 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ [])
used-first = refl , refl , refl

-- The sibling needs a longer index, which both have from then on. The wish was about the old
-- one, so the new one stays.
replaced : (still-wished 2 9 (two-share then clear 1 [] ∷ []) ≡ wish 1 0 [] ∷ []) × (still-wished 2 9 (two-share then clear 1 [] ∷ lookup 0 0 ∷ []) ≡ [])
         × (costs 2 9 (two-share then clear 1 [] ∷ lookup 0 0 ∷ release 0 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 5 ∷ [])
replaced = refl , refl , refl

-- A session that is forked from one with a wish has none. It keeps the version until it goes.
forked-later : costs 3 9 (two-share then clear 1 [] ∷ fork 1 ∷ release 0 ∷ release 2 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ []
forked-later = refl

-- Two families. What is given back is the version of the session that went. The other family
-- keeps its version, its place and its wish.
unrelated : List (Command Nat)
unrelated = two-share then open-new two ∷ lookup 2 1 ∷ fork 2 ∷ clear 1 [] ∷ clear 3 [] ∷ release 0 ∷ []

other-family : (costs 4 9 unrelated ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ 1 ∷ []) × (still-wished 4 9 unrelated ≡ wish 3 1 [] ∷ [])
             × (left-with 4 9 unrelated ≡ (3 , 2 , just 1 , 1) ∷ (1 , 0 , just 2 , 0) ∷ (2 , 2 , just 1 , 1) ∷ [])
other-family = refl , refl , refl

------------------------------------------------------------------------
-- 4. Conflicting wishes. The index has five places, two of them on each side.

both-sides : List (Command Nat)
both-sides = open-new six ∷ lookup 0 5 ∷ lookup 0 0 ∷ fork 0 ∷ []

-- The parts lie apart: nothing goes. When one of the two changes its mind, the common part goes.
apart : (costs 2 9 (both-sides then clear 0 (true ∷ []) ∷ clear 1 (false ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 5 ∷ 5 ∷ [])
      × (costs 2 9 (both-sides then clear 0 (true ∷ []) ∷ clear 1 (false ∷ []) ∷ clear 1 (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 5 ∷ 5 ∷ 3 ∷ [])
      × (costs 2 9 (both-sides then clear 0 (true ∷ []) ∷ clear 1 (false ∷ []) ∷ release 0 ∷ []) ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 5 ∷ 5 ∷ 3 ∷ [])
apart = refl , refl , refl

-- One part lies in the other: the smaller one goes. With it the version is replaced, so the
-- rest of the larger wish is lost, also when the other session goes.
nested : (costs 2 9 (both-sides then clear 0 (true ∷ []) ∷ clear 1 [] ∷ release 0 ∷ []) ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 5 ∷ 3 ∷ 3 ∷ [])
       × (still-wished 2 9 (both-sides then clear 0 (true ∷ []) ∷ clear 1 [] ∷ []) ≡ [])
nested = refl , refl

------------------------------------------------------------------------
-- 5. Limits

-- It is false that wishes never charge more than CA32L does. Here places are given back, and
-- another family takes them, and more, since the budget has room now.
charged-more : List (Command Nat)
charged-more = two-share then clear 1 (true ∷ []) ∷ release 0 ∷ open-new six ∷ lookup 2 5 ∷ []

not-always-less : (costs 2 5 charged-more ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 1 ∷ 1 ∷ 4 ∷ []) × (thrift 2 5 charged-more ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ []) × (said 2 5 charged-more ≡ words 2 5 charged-more)
not-always-less = refl , refl , refl

-- A session without an index has nothing to wish. A wish that would give nothing back stays,
-- at most one for each session. Names that nobody has are refused.
edges : (still-wished 1 9 (open-new six ∷ clear 0 [] ∷ []) ≡ []) × (still-wished 1 9 (open-new six ∷ lookup 0 5 ∷ clear 0 [] ∷ []) ≡ [])
      × (still-wished 1 9 (open-new six ∷ lookup 0 5 ∷ clear 0 [] ∷ clear 0 [] ∷ clear 0 (true ∷ []) ∷ []) ≡ wish 0 1 (true ∷ []) ∷ [])
      × (said 1 9 (clear 0 [] ∷ open-new six ∷ clear 7 [] ∷ clear 0 [] ∷ []) ≡ no no-session ∷ new 0 ∷ no no-session ∷ done ∷ [])
edges = refl , refl , refl , refl

------------------------------------------------------------------------
-- 6. Wrong ways

places : Wishing Nat → Nat
places W = charge (bare (Commons.members (Wishing.pool W)))

-- After the sibling had looked up and gone, with the wish as it was made
late : (Command Nat) → List Wish × Commons Nat
late c = go (after (two-share then clear 1 [] ∷ []) (no-wishes 2 9))
  where
  go : Wishing Nat → List Wish × Commons Nat
  go (wishing ws P) = ws , snd (told (release 0) (snd (told c P)))

-- Wrong: a wish that knows only its session. It clears the longer index, for which nobody asked.
any-version : Nat → List Wish → List Wish
any-version j = map (λ w → wish (Wish.who w) j (Wish.part w))

by-version by-name : Command Nat → Nat → Nat
by-version c j = places (settle (fst (late c)) j (snd (late c)))
by-name    c j = places (settle (any-version j (fst (late c))) j (snd (late c)))

version-counts : (by-version (lookup 0 0) 1 ≡ 5) × (by-name (lookup 0 0) 1 ≡ 0) × (by-version (lookup 0 5) 0 ≡ 0)
version-counts = refl , refl , refl

-- Wrong: a wish that outlives the next use. The session that looked up loses its places.
use-counts : (by-version (lookup 1 5) 0 ≡ 0) × (costs 2 9 (two-share then clear 1 [] ∷ lookup 1 5 ∷ release 0 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
use-counts = refl , refl

-- Wrong: the newest wish decides. Session 0 gives up the other side only, and loses this one.
newest-decides : Wishing Nat → Nat → Wishing Nat
newest-decides (wishing ws@(w ∷ _) P) j = go (holder j (Commons.members P))
  where
  go : Maybe (Member Nat) → Wishing Nat
  go nothing  = wishing ws P
  go (just M) = settled-by ws j (just (Wish.part w)) M P
newest-decides W                      j = W

all-count : (places (newest-decides (after (both-sides then clear 0 (true ∷ []) ∷ clear 1 (false ∷ []) ∷ []) (no-wishes 2 9)) 1) ≡ 3)
          × (places (after (both-sides then clear 0 (true ∷ []) ∷ clear 1 (false ∷ []) ∷ []) (no-wishes 2 9)) ≡ 5)
all-count = refl , refl
