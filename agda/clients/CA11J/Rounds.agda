{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the part that runs of the third search that a client can choose: by rounds.
-- It goes depth first up to a limit on the open choices of a path, keeps each subtree at
-- which the limit stopped it, and then goes on from those with the limit raised by one.
-- It is CA14G's `Keep`, and Tim chose it on 25 December to be offered by name. No proof is
-- here; CA11J.RoundsCertified has what holds of it.
--
-- It isn't an `Engine` of CA11J.Engines, on purpose. All engines return one list, and this
-- search has an order of its own. An engine gets a fuel, which says how deep it may go.
-- This one gets a quota, which says how long it may work before it hands over what it has.
--
-- `first`, the limit of the first round, is its only setting. With 0 the cheapest answers
-- come first. With a limit that is high enough there is one round, and the order is
-- depth first. That a round raises the limit by one is fixed: no work is repeated, so a
-- larger step would save next to nothing, and could go far too deep (REPORT-CA14G, 4).
--
-- The decisions are kept in the runtime's list. CA11J.RoundsStores offers compressed paths
-- too, by name, and says where they save time and where they cost memory. A client that
-- wants to know what a request cost, or to put its search away and resume it later, takes
-- its requests from CA11J.RoundsCounted. What a transition is depends on the machine here:
-- change it, or the order, only together with `counting-version` there.
module CA11J.Rounds where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine using (Item; item; Waiting; onto; module Keep)

-- What a client holds between two requests: the subtrees of this round that are still to
-- be searched, and those that wait for the next. No answer is in it, so none can be
-- forgotten there. Its fields are public: what is proved is about sessions that begin with
-- `by-rounds` and go from one request to the next, and not about any that a client makes up.
record Session (A : Set) : Set where
  constructor session
  field
    pending : List (Item A)
    waiting : List (Waiting A)

by-rounds : {A : Set} (first : Nat) → Tree A → Session A
by-rounds first t = session (item first [] t ∷ []) []

-- CA14G has the step from one limit to the next as a number, less one, and a rule for how
-- it changes. Here it is one, always.
by-one : Nat → Nat
by-one g = g

resumed : {A : Set} → Session A → Keep.Search A
resumed (session ps ws) = Keep.search′ zero (Keep.state [] ps ws)

paused : {A : Set} → Keep.Search A → List A × Session A
paused (Keep.search′ _ (Keep.state vs ps ws)) = onto vs [] , session ps ws

-- What a client asks for. The two numbers bound different things, so each has a name. The
-- search stops at whichever comes first. Neither is a time, and with 0 as the quota no
-- request gets anywhere. A new round counts as one transition, however much waits for it.
infix 6 _answers-within_
record Request : Set where
  constructor _answers-within_
  field
    wanted : Nat          -- answers, at most
    quota  : Nat          -- transitions of the search, at most

-- The next answers. There are fewer than wanted if nothing is left or the quota is spent.
--
-- Match on the result, or pass it to a function. If a client names it with `let` or `where`
-- and uses both parts, the compiled program can run the search twice.
--
-- It is opaque for the sake of the compiled program. Agda unfolds what stands in a `with`,
-- and a record becomes its fields there. A client that wrote `with more r s` had the
-- search run once for the answers, and once for each field of the session that is left.
-- The results were right. A proof that has to look inside says `unfolding more`.
opaque
  more : {A : Set} → Request → Session A → List A × Session A
  more (k answers-within quota) s = paused (Keep.ask by-one k quota (resumed s))

-- `exhausted`: no subtree is left, so a client that threaded its session from `by-rounds`
-- has every answer. `cut`: a subtree is left. It may hold only failures, so a client can
-- have every answer and still read `cut`: CA11J.RoundsControls.complete-but-cut.
state-of : {A : Set} → Session A → Status
state-of (session [] []) = exhausted
state-of (session _  _)  = cut

-- Several requests, one after the other: all that they gave, in order. Each result goes to
-- a function as its argument, and not to a name in a `where`: such a name is a function of
-- its own in the compiled program, and each use would run the search again.
serve : {A : Set} → List Request → Session A → List A × Session A
serve-on : {A : Set} → List Request → List A × Session A → List A × Session A
serve []       s = [] , s
serve (r ∷ rs) s = serve-on rs (more r s)
serve-on rs (vs , s) = before vs (serve rs s)
  where
  before : {A : Set} → List A → List A × Session A → List A × Session A
  before vs (ws , s) = (vs ++ ws) , s

given : {A : Set} → List Request → Session A → Outcome A
given rs s = whole (serve rs s)
  where
  whole : {A : Set} → List A × Session A → Outcome A
  whole (vs , s) = outcome vs (state-of s)
