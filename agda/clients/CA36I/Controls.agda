{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, closed cases as text, by computation. The query has b = 1, t = 4 and c = 1, and two
-- rows, which were worked out by hand in CA35I.Controls: x + y = 0 with z = 1, and x + y = 2 with
-- z = 0. No other module imports this one.
module CA36I.Controls where

open import Kics.Base
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA22M.Program using (words)
open import Saved.Driver
open import Saved.Header using (save)
open import Saved.Opening using (owner-of)
open import Saved.Print using (print-it)
open import CA35I.Bundles using (Bundle; bundle; bundles; numbers-of; bundle-of; there-and-back; tree-of)
import CA35I.Program as Before
open import CA36I.Layouts using (Layout; sum-first; z-first; bare; named; _in-notation_; Row; Sign; row-as; numeral; comma)
open import CA36I.Envelope
open import CA36I.Bound using (Bound-queries; bound; bound-queries)
open import CA36I.Program

plain other labelled : Layout
plain    = sum-first in-notation bare
other    = z-first in-notation bare
labelled = z-first in-notation named

policy-of : Layout → Other → Untagged → Policy
policy-of l o u = record { now = l ; if-other = o ; if-untagged = u }

says : Policy → String → String
says P s = respond whole-form (bundle-app P) (words (primStringToList s))

-- The landed client, which has no envelope, and the clients with a bound display
landed : String → String
landed s = perform whole-form Before.bundle-client (words (primStringToList s))

bound-says : (B : Bound-queries) (w : Nat) → ((q : Bound-queries.Query B) → length (Bound-queries.numbers B q) ≡ w) → String → String
bound-says B w f s = perform whole-form (client-of B w f) (words (primStringToList s))

as-text : List Symbol → String
as-text s = primStringFromList (letters s)

after-one at-end : List Symbol
after-one = save (owner-of bundles (bundle 1 4 1)) 0 20
at-end    = save (owner-of bundles (bundle 1 4 1)) 0 40

-- The second process, asked to go on from a text
go : List Symbol → String
go s = "o l 90 - 1 4 1 " & as-text s & " a20 p9,99"

------------------------------------------------------------------------
-- 1. One layout, and another process that writes the other way round

opaque
  unfolding more-counted more-countedᶜ from-list

  first-process : says (policy-of plain refuse-other refuse-untagged) "n l 1 4 1 0 p1,99" ≡ "0,1 | 20 cut\n" & as-text (seal plain after-one) & "\n"
  first-process = refl

  unchanged : says (policy-of plain refuse-other refuse-untagged) (go (seal plain after-one)) ≡ "there\n2,0 | 40 exhausted\n" & as-text (seal plain at-end) & "\n"
  unchanged = refl

  -- Fields swapped: no page. test/refused/CA36I/SwappedPage.agda claims one.
  swapped-refused : says (policy-of other refuse-other refuse-untagged) (go (seal plain after-one)) ≡ "other layout: sum first\n"
  swapped-refused = refl

  -- Or the page in the layout of the text, which is also the layout of the new text
  swapped-keeps : says (policy-of other keep-theirs refuse-untagged) (go (seal plain after-one)) ≡ "there\n2,0 | 40 exhausted\n" & as-text (seal plain at-end) & "\n"
  swapped-keeps = refl

  with-names : says (policy-of plain keep-theirs refuse-untagged) (go (seal labelled after-one)) ≡ "there\nz=0,x+y=2 | 40 exhausted\n" & as-text (seal labelled at-end) & "\n"
  with-names = refl

------------------------------------------------------------------------
-- 2. Texts from before

opaque
  unfolding more-counted more-countedᶜ from-list

  legacy-refused : says (policy-of plain keep-theirs refuse-untagged) (go after-one) ≡ "no layout is stored with this text\n"
  legacy-refused = refl

  legacy-right : says (policy-of plain keep-theirs (taken-as plain)) (go after-one) ≡ "there\n2,0 | 40 exhausted\n" & as-text (seal plain at-end) & "\n"
  legacy-right = refl

  -- The caller is wrong about the layout, and nothing can notice it.
  legacy-wrong : says (policy-of plain keep-theirs (taken-as other)) (go after-one) ≡ "there\n0,2 | 40 exhausted\n" & as-text (seal other at-end) & "\n"
  legacy-wrong = refl

  -- The landed client doesn't take an envelope.
  landed-refuses : landed (go (seal plain after-one)) ≡ "other format\n"
  landed-refuses = refl

unknown-code : says (policy-of plain keep-theirs (taken-as plain)) (go (Symbol.d0 ∷ Symbol.end ∷ Symbol.d1 ∷ Symbol.end ∷ Symbol.d8 ∷ Symbol.d4 ∷ Symbol.end ∷ after-one)) ≡ "unknown layout\n"
unknown-code = refl

------------------------------------------------------------------------
-- 3. A tag beside a display that anybody can write. Two programs with one tag, and a row that they
-- write in two ways. So a tag alone says nothing about a display.
-- An `App` has no place for a display, so this mistake can't be written there.

record Tagged : Set where
  field
    tag     : Nat
    display : Nat × Nat → List String

honest careless : Tagged
honest   = record { tag = 85 ; display = pair }
careless = record { tag = 85 ; display = λ { (a , c) → pair (c , a) } }

tag-says-nothing : (Tagged.tag honest ≡ Tagged.tag careless) × (Tagged.display honest (2 , 0) ≡ Tagged.display careless (2 , 0) → ⊥)
tag-says-nothing = refl , λ ()

------------------------------------------------------------------------
-- 4. The display in the print. The text of another display is refused, and so is that of the same display in other code.

swapped rewritten : Bound-queries
swapped = record { Query = Bundle ; numbers = numbers-of ; query = bundle-of ; back = there-and-back ; tree = tree-of ; display = row-as other ; print = print-it }

by-hand : Row → List Sign
by-hand (a , c) = numeral a ++ comma ∷ numeral c

rewritten = record { Query = Bundle ; numbers = numbers-of ; query = bundle-of ; back = there-and-back ; tree = tree-of ; display = by-hand ; print = print-it }

same-display : (r : Row) → Bound-queries.display rewritten r ≡ Bound-queries.display bound r
same-display r = refl

opaque
  unfolding more-counted more-countedᶜ from-list

  bound-goes-on : bound-says bound 3 (λ { (bundle _ _ _) → refl }) (go (save (owner-of (bound-queries bound) (bundle 1 4 1)) 0 20))
    ≡ "there\n2,0 | 40 exhausted\n" & as-text (save (owner-of (bound-queries bound) (bundle 1 4 1)) 0 40) & "\n"
  bound-goes-on = refl

bound-refuses : (bound-says bound 3 (λ { (bundle _ _ _) → refl }) (go (save (owner-of (bound-queries swapped) (bundle 1 4 1)) 0 20)) ≡ "other program\n")
              × (bound-says bound 3 (λ { (bundle _ _ _) → refl }) (go (save (owner-of (bound-queries rewritten) (bundle 1 4 1)) 0 20)) ≡ "other program\n")
              × (bound-says bound 3 (λ { (bundle _ _ _) → refl }) (go after-one) ≡ "other program\n")
bound-refuses = refl , refl , refl
