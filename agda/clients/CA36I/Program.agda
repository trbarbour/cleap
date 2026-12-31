{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, an application around Saved.Driver, for queries whose answers are rows. Requests are
-- read by the driver, as in Saved.Program. The texts have an envelope (CA36I.Envelope), and rows
-- are written in the layout that comes with an answer. So an application gives no function that
-- writes rows. It gives a policy.
--
-- `bound-program` is the other way (CA36I.Bound), a client of the driver as it is.
module CA36I.Program where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA22M.Client using (Shown)
open import Saved.Driver
open import Saved.Opening using (Queries)
open import Saved.Replies
open import CA35I.Bundles using (Bundle; bundle; bundles; numbers-of; bundle-of; there-and-back; tree-of)
open import CA36I.Layouts using (Row; Sign; Layout; Order; Notation; sum-first; z-first; bare; named; _in-notation_; row-as) renaming (letters to characters)
open import CA36I.Envelope
open import CA36I.Bound using (Bound-queries; bound-queries; bound)
open import CA36I.Frozen using ()

record App : Set₁ where
  field
    rows : Row-queries
  open Row-queries rows
  field
    width  : Nat
    fits   : (q : Query) → length (numbers q) ≡ width
    policy : Policy

written-by : (Row → List Sign) → Row → List String
written-by display r = primStringFromList (characters (display r)) ∷ []

name-of : Layout → String
name-of (o in-notation n) = order-name o & notation-name n
  where
  order-name : Order → String
  order-name sum-first = "sum first"
  order-name z-first   = "z first"
  notation-name : Notation → String
  notation-name bare  = ""
  notation-name named = ", with names"

why-unopened : Unopened → String
why-unopened no-envelope        = "no layout is stored with this text\n"
why-unopened an-other-version   = "other envelope\n"
why-unopened an-unknown-layout  = "unknown layout\n"
why-unopened (another-layout l) = "other layout: " & name-of l & "\n"

module _ (F : Form) (A : App) where
  open App A
  open Policy policy using (now)

  client-in : Layout → Client
  client-in l = record { queries = queries-of rows ; width = width ; fits = fits ; parts = written-by (row-as l) }

  all-in : Layout → Told (queries-of rows) → String
  all-in l (ends-with s) = stored (client-in l) (seal-if l s)
  all-in l (o then t)    = line (client-in l) o & all-in l t

  reply-text : Layout → Reply (queries-of rows) → String
  reply-text l (told t) = all-in l t
  reply-text l r        = written (client-in l) r

  answered-text : Answered policy (queries-of rows) → String
  answered-text (unopened why)   = why-unopened why
  answered-text (written-in l r) = reply-text l r

  respond : Words → String
  respond ws = by (asked F (client-in now) ws)
    where
    by : Maybe (Asked (queries-of rows)) → String
    by (just a) = answered-text (answer-in policy a)
    by nothing  = none

  each-of : String → String
  each-of input = each-line respond [] (primStringToList input)

------------------------------------------------------------------------
-- The bundle queries

bundle-rows : Row-queries
bundle-rows = record { Query = Bundle ; numbers = numbers-of ; query = bundle-of ; back = there-and-back ; tree = tree-of ; print = Queries.print bundles }

bundle-app : Policy → App
bundle-app P = record { rows = bundle-rows ; width = 3 ; fits = λ { (bundle _ _ _) → refl } ; policy = P }

strict-policy : Policy
strict-policy = record { now = sum-first in-notation bare ; if-other = refuse-other ; if-untagged = refuse-untagged }

program : String → String
program = each-of whole-form (bundle-app strict-policy)

-- The one way to a client: it writes with the display that its print covers.
client-of : (B : Bound-queries) (width : Nat) → ((q : Bound-queries.Query B) → length (Bound-queries.numbers B q) ≡ width) → Client
client-of B width fits = record { queries = bound-queries B ; width = width ; fits = fits ; parts = written-by (Bound-queries.display B) }

bound-program : String → String
bound-program = every-line whole-form (client-of bound 3 λ { (bundle _ _ _) → refl })
