{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28I, the part that runs: CA26H's opening, where each page is shown to an admission function
-- before it is passed on. If that says no, the caller hears only `vetoed`, and the search is the
-- one from before the page. The new transitions that the page made stay charged to the
-- allowance, since the work was done. So a client that vetoes for ever still can't work for ever.
--
-- The search from before a page has to be kept until the page is judged. For work and moves there
-- is nothing to judge, and nothing is kept: one clause for each event, so that a replay
-- doesn't hold the session that it replaces.
module CA28I.Veto where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Event; work; page; move-to)
open import CA24O.Opening using (Funded)
import CA26H.Paged as H
open H using (Paged; _with-pages_; _replaying_adding_and_)
open import Saved.Opening using (Queries)

-- May this page be passed on? Its answers, number and status are there to look at.
Admission : Set → Set
Admission A = H.Seen A → Bool

none all : {A : Set} → Admission A
none _ = false
all  _ = true

data Said (A : Set) : Set where
  passed : H.Seen A → Said A
  vetoed : Said A

module _ (Q : Queries) where
  open Queries Q

  -- What is said, the transitions made again, the new ones, and the search afterwards. No record,
  -- for the reason given at CA23D.Limited.Step.
  data Handled (q : Query) : Set where
    _again_new_then_ : Said Answer → (replayed attempted : Nat) → Paged Q q → Handled q

  untried : {q : Query} → H.Handled Q q → Handled q
  untried (o replaying n adding m and r) = passed o again n new m then r

  tried : {q : Query} → Admission Answer → Funded Q q → (P : Nat) → H.Handled Q q → Handled q
  tried {q} admit old P (o replaying n adding m and r) = by (admit o)
    where
    by : Bool → Handled q
    by true  = passed o again n new m then r
    by false = vetoed again n new m then (old with-pages (P - m))

  handle : {q : Query} → Admission Answer → Event → Paged Q q → Handled q
  handle admit e@(page _)    r@(old with-pages P) = tried admit old P (H.handle Q e r)
  handle admit e@(work _)    r                    = untried (H.handle Q e r)
  handle admit e@(move-to _) r                    = untried (H.handle Q e r)

  -- A caller decides by what it was told so far on the next event, and on what it will admit.
  data Caller : Set where
    done : Caller
    ask  : Event → Admission Answer → (Said Answer → Caller) → Caller

  asks : Admission Answer → List Event → Caller
  asks admit []       = done
  asks admit (e ∷ es) = ask e admit λ _ → asks admit es

  Line : Set
  Line = Said Answer × (Nat × Nat)

  see      : {q : Query} → Caller → Paged Q q → List Line
  see-then : {q : Query} → (Said Answer → Caller) → Handled q → List Line
  see done            r = []
  see (ask e admit k) r = see-then k (handle admit e r)
  see-then k (o again n new m then r) = (o , (n , m)) ∷ see (k o) r
