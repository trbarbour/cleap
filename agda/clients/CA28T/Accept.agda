{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28T, what computes: a client receives changes to the answers of x + y = t over a
-- line that can lose, repeat and reorder them. New answers can belong between old ones, so a
-- change is a patch: it says which slice it starts from, which one it leads to, and for which
-- limit of fuel. The client keeps the name of its slice, a number and a status, and hands the
-- insertions on.
module CA28T.Accept where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import CA13D.Arithmetic using (_≤ᵇ_; choose)
open import CA19H.Rule using (rule)
open import CA24H.Even using (Paid; none; ends; whole; paid; listed)
open import CA27L.Insert using (Edit; insert; apply; edit; nothing-new)

-- x + y = t, x up to b, y up to c
data Query : Set where
  adding : (t b c : Nat) → Query

-- `base` is the slice that `change` starts from, `new` is the slice under `limit`, and `end`
-- is the status there.
data Message : Set where
  patch : (about : Query) (base new : Paid) (limit : Nat) (change : Edit) (end : Status) → Message

-- The client has this slice. It is right for every limit from the last one it accepted up to
-- below `below`, which is 0 before the first message.
data Held : Set where
  held : (slice : Paid) (below : Nat) (end : Status) → Held

nothing-yet : Held
nothing-yet = held none 0 cut

data Verdict : Set where
  taken     : Verdict      -- the insertion is the next one
  no-rows   : Verdict      -- the slice is here already: the limit and the status are news
  other     : Verdict      -- of another query
  stale     : Verdict      -- for a limit that is known already
  gap       : Verdict      -- it starts from a slice that isn't here yet
  overtaken : Verdict      -- it starts from a slice that has been left

data Step : Set where
  step : Held → Verdict → Edit → Step

-- Two comparisons, whatever the numbers are. CA27L's `_is_` counts both numbers down.
equal : Nat → Nat → Bool
equal m n = choose (m ≤ᵇ n) (n ≤ᵇ m) false

same : Query → Query → Bool
same (adding t b c) (adding t′ b′ c′) = choose (equal t t′) (choose (equal b b′) (equal c c′) false) false

same-slice? : Paid → Paid → Bool
same-slice? none  none  = true
same-slice? ends  ends  = true
same-slice? whole whole = true
same-slice? none  ends  = false
same-slice? none  whole = false
same-slice? ends  none  = false
same-slice? ends  whole = false
same-slice? whole none  = false
same-slice? whole ends  = false

-- Why a patch doesn't fit, by its base and the slice that is here
misfit : (base here : Paid) → Verdict
misfit none  here  = overtaken
misfit ends  none  = gap
misfit ends  ends  = overtaken
misfit ends  whole = overtaken
misfit whole here  = gap

module _ (q : Query) where

  accept  : Held → Message → Step
  if-same : Bool → Held → (base new : Paid) → Nat → Edit → Status → Step
  if-new  : Bool → Held → (base new : Paid) → Nat → Edit → Status → Step
  if-here : Bool → Held → (base new : Paid) → Nat → Edit → Status → Step
  if-fits : Bool → Held → (base new : Paid) → Nat → Edit → Status → Step

  accept m (patch q′ base new limit e s) = if-same (same q q′) m base new limit e s
  if-same false m            base new limit e s = step m other nothing-new
  if-same true  (held p k z) base new limit e s = if-new (k ≤ᵇ limit) (held p k z) base new limit e s
  if-new  false m            base new limit e s = step m stale nothing-new
  if-new  true  (held p k z) base new limit e s = if-here (same-slice? new p) (held p k z) base new limit e s
  if-here true  (held p k z) base new limit e s = step (held p (suc limit) s) no-rows nothing-new
  if-here false (held p k z) base new limit e s = if-fits (same-slice? base p) (held p k z) base new limit e s
  if-fits true  m            base new limit e s = step (held new (suc limit) s) taken e
  if-fits false (held p k z) base new limit e s = step (held p k z) (misfit base p) nothing-new

  -- One message after the other
  heard : Held → List Message → List Step
  then  : Step → List Message → List Step
  heard m []       = []
  heard m (r ∷ rs) = then (accept m r) rs
  then (step m d e) rs = step m d e ∷ heard m rs

after : Step → Held
after (step m _ _) = m

last : Held → List Step → Held
last m []                = m
last _ (step m _ _ ∷ ws) = last m ws

-- What the holder of the rows does with the insertions
handed : List (Nat × Nat) → List Step → List (Nat × Nat)
handed vs []                = vs
handed vs (step _ _ e ∷ ws) = handed (apply e vs) ws

slice-of : Held → Paid
slice-of (held p _ _) = p

known : Held → Nat
known (held _ k _) = k

end-of : Held → Status
end-of (held _ _ s) = s

------------------------------------------------------------------------
-- The server keeps nothing. It makes the patch from the slice that it is asked from.

serve : Query → (base : Paid) (limit : Nat) → Message
serve (adding t b c) base limit = from (paid t b c limit)
  where
  from : Paid → Message
  from new = patch (adding t b c) base new limit (edit base new t b c) (rule b c limit)

------------------------------------------------------------------------
-- A message from a sender that isn't trusted: is it the one that a right server would send?
-- The names and the status take a few operations, and the rows are compared one by one.

same-status : Status → Status → Bool
same-status cut       cut       = true
same-status exhausted exhausted = true
same-status cut       exhausted = false
same-status exhausted cut       = false

same-rows : List (Nat × Nat) → List (Nat × Nat) → Bool
same-rows []             []             = true
same-rows []             (_ ∷ _)        = false
same-rows (_ ∷ _)        []             = false
same-rows ((x , y) ∷ vs) ((u , v) ∷ ws) = choose (equal x u) (choose (equal y v) (same-rows vs ws) false) false

same-edit : Edit → Edit → Bool
same-edit (insert n rows) (insert n′ rows′) = choose (equal n n′) (same-rows rows rows′) false

vouched : Message → Bool
vouched (patch (adding t b c) base new limit e s) = by (paid t b c limit)
  where
  by : Paid → Bool
  by p = choose (same-slice? new p) (choose (same-status s (rule b c limit)) (same-edit e (edit base p t b c)) false) false
