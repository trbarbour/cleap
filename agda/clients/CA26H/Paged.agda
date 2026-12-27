{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26H, the part that runs: a saved search opened with a credit (CA24O), which has a second
-- allowance for new work. The credit pays for transitions that are made again, up to the
-- number. The allowance pays for those that pages add after it. Neither pays for the other.
--
-- A page is asked of the search with its own quota or with what is left of the allowance,
-- whichever is smaller. So no page is refused beforehand: one that ends early is served in
-- full, however large its quota was. If the allowance stopped it, the page has a name of
-- its own:
--
--   passed (answered vs T cut)   the request had all that it asked for: k answers, or its quota
--   out-of-pages vs T            the service has no more new work to give. These are the answers
--                                found on the way. The request itself wasn't answered in full
--
-- Nothing is lost by it. The search stands at the number T, and its text can be stored.
module CA26H.Paged where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Event; work; page; move-to; Client; client; Shown; answered; there; suspended; out-of-credit; no-such-number)
open import CA24O.Opening as O using (Funded; _from-first_; _costing_and_; open-funded)
open import Saved.Header using (First; Refusal)
open import Saved.Opening using (Queries)

data Seen (A : Set) : Set where
  passed       : Shown A → Seen A
  out-of-pages : List A → (number : Nat) → Seen A

-- What an event may ask for when P transitions of new work are left.
within-pages : (P : Nat) → Event → Event
within-pages P (page (k answers-within q)) = page (k answers-within smaller q P)
within-pages P (work w)                    = work w
within-pages P (move-to h)                 = move-to h

-- Had the request a larger quota than was left?
clipped : (P : Nat) → Event → Bool
clipped P (page (_ answers-within q)) = P < q
clipped P (work _)                    = false
clipped P (move-to _)                 = false

wanted-by : Event → Nat
wanted-by (page (k answers-within _)) = k
wanted-by (work _)                    = 0
wanted-by (move-to _)                 = 0

module _ {A : Set} where

  -- Fewer answers than wanted, and the search could go on: then the quota stopped it.
  stopped : (short few : Bool) → List A → (T : Nat) → Status → Seen A
  stopped true true vs T cut = out-of-pages vs T
  stopped _    _    vs T st  = passed (answered vs T st)

  judged : (short : Bool) (k : Nat) → Shown A → Seen A
  judged short k (answered vs T st) = stopped short (length vs < k) vs T st
  judged short k there              = passed there
  judged short k (suspended m)      = passed (suspended m)
  judged short k (out-of-credit m)  = passed (out-of-credit m)
  judged short k no-such-number     = passed no-such-number

  -- The new work of a step: how far the number went.
  gone : (before : Nat) → Shown A → Nat
  gone T (answered _ T′ _) = T′ - T
  gone T there             = 0
  gone T (suspended _)     = 0
  gone T (out-of-credit _) = 0
  gone T no-such-number    = 0

module _ (Q : Queries) where
  open Queries Q

  number-of : {q : Query} → Funded Q q → Nat
  number-of (client T _ _ from-first _) = T

  infixl 19 _with-pages_
  data Paged (q : Query) : Set where
    _with-pages_ : Funded Q q → (allowance : Nat) → Paged q

  data Opened (q : Query) : Set where
    refused : Refusal → Opened q
    opened  : Paged q → Opened q

  -- What is seen, the transitions made again, the new ones, and the search afterwards. No record,
  -- for the reason given at CA23D.Limited.Step.
  data Handled (q : Query) : Set where
    _replaying_adding_and_ : Seen Answer → (again new : Nat) → Paged q → Handled q

  -- The text is judged by Saved. A refused one costs nothing of either.
  open-paged : (credit allowance limit : Nat) → First → (q : Query) → Keeping → List Symbol → Opened q
  open-paged C P limit w q h text = by (open-funded Q C limit w q h text)
    where
    by : O.Opened Q q → Opened q
    by (O.refused why) = refused why
    by (O.opened r)    = opened (r with-pages P)

  settle : {q : Query} (P T : Nat) → Event → O.Stepped Q q → Handled q
  settle P T e (o costing n and r) = judged (clipped P e) (wanted-by e) o replaying n adding gone T o and (r with-pages (P - gone T o))

  handle : {q : Query} → Event → Paged q → Handled q
  handle e (r with-pages P) = settle P (number-of r) e (O.handle Q (within-pages P e) r)

  text-of : {q : Query} → Paged q → Maybe (List Symbol)
  text-of (r with-pages _) = O.text-of Q r

  -- What is seen for each event with both charges, as soon as it is there.
  Line : Set
  Line = Seen Answer × (Nat × Nat)

  see      : {q : Query} → List Event → Paged q → List Line
  see-then : {q : Query} → List Event → Handled q → List Line
  see []       r = []
  see (e ∷ es) r = see-then es (handle e r)
  see-then es (o replaying n adding m and r) = (o , (n , m)) ∷ see es r
