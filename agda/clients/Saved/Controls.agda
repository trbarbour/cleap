{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, small cases with results written by hand. `deep` (CA12A) has the answers 2
-- and 1, after 3 and 8 of its 9 transitions, with the first limit 1. `twin` is a search
-- with as many transitions and other answers.
module Saved.Controls where

open import Kics.Base
open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Float using (Float)
open import Agda.Builtin.Nat using () renaming (_==_ to _==ᴺ_)
open import Agda.Builtin.Word using (Word64; primWord64FromNat)
open import Kics.Runtime hiding (run)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsCounted using (counting-version)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol; end; write)
open import CA22M.Client hiding (refused)
open import CA22M.Exact using (calls)
open import Saved.Check
open import Saved.Header hiding (refused; after)

open import Saved.Opening
open import Saved.OpeningRight
open import Saved.Print using (Print; number-of-print; print-it)
open Symbol

------------------------------------------------------------------------
-- A client

data Small : Set where
  the-deep the-twin : Small

small-numbers : Small → List Nat
small-numbers the-deep = 7 ∷ []
small-numbers the-twin = 8 ∷ []

small-of : List Nat → Maybe Small
small-of (7 ∷ []) = just the-deep
small-of (8 ∷ []) = just the-twin
small-of _        = nothing

small-back : (q : Small) → small-of (small-numbers q) ≡ just q
small-back the-deep = refl
small-back the-twin = refl

plus-ten : Tree Nat → Tree Nat
plus-ten (ret v)        = ret (10 + v)
plus-ten (choice i l r) = choice i (plus-ten l) (plus-ten r)
plus-ten fail           = fail

small-tree : Small → Tree Nat
small-tree the-deep = deep
small-tree the-twin = plus-ten deep

small : Queries
small = record { Query = Small ; Answer = Nat ; numbers = small-numbers ; query = small-of ; back = small-back ; tree = small-tree ; print = print-it }

mine twins : Owner
mine  = owner-of small the-deep
twins = owner-of small the-twin

-- Each kind of literal counts by its value. Agda has no way to write a word but this one,
-- so the case of the macro for a word literal isn't reached here.
ratio other-ratio zero-ratio minus-zero : ⊤ → Float
ratio _       = 1.0
other-ratio _ = 2.0
zero-ratio _  = 0.0
minus-zero _  = -0.0
word other-word : ⊤ → Word64
word _       = primWord64FromNat 1
other-word _ = primWord64FromNat 2
letter other-letter : ⊤ → Char
letter _       = 'a'
other-letter _ = 'b'

same-print : {F G F′ G′ : Set} {f : F} {g : G} {f′ : F′} {g′ : G′} → Print f g → Print f′ g′ → Bool
same-print a b = number-of-print a ==ᴺ number-of-print b

literals-count : (same-print {f = ratio} {ratio} {ratio} {other-ratio} print-it print-it ≡ false)
               × ((same-print {f = ratio} {zero-ratio} {ratio} {minus-zero} print-it print-it ≡ false)
               × ((same-print {f = ratio} {word} {ratio} {other-word} print-it print-it ≡ false)
               × (same-print {f = ratio} {letter} {ratio} {other-letter} print-it print-it ≡ false)))
literals-count = refl , (refl , (refl , refl))

-- A text with these numbers and the right check number.
text : List Nat → List Symbol
text ns = closed (write ns)

------------------------------------------------------------------------
-- Refusals by the text, each with a text that is right in all other parts

p : Nat
p = program mine

its-own : text (1 ∷ counting-version ∷ p ∷ 7 ∷ 1 ∷ 3 ∷ []) ≡ save mine 1 3
its-own = refl
accepted : admit 60 as-stored mine (save mine 1 3) ≡ admitted 1 3
accepted = refl

wrong-but-valid : (admit 60 as-stored mine (text (2 ∷ counting-version ∷ p ∷ 7 ∷ 1 ∷ 3 ∷ [])) ≡ Admitted.refused other-format)
                × ((admit 60 as-stored mine (text (1 ∷ suc counting-version ∷ p ∷ 7 ∷ 1 ∷ 3 ∷ [])) ≡ Admitted.refused other-counting)
                × ((admit 60 as-stored mine (text (1 ∷ counting-version ∷ suc p ∷ 7 ∷ 1 ∷ 3 ∷ [])) ≡ Admitted.refused other-program)
                × (admit 60 as-stored mine (save twins 1 3) ≡ Admitted.refused other-query)))
wrong-but-valid = refl , (refl , (refl , refl))

-- Nothing, one number, a number too many or too few, a zero in front, a second end.
not-a-text : (admit 60 as-stored mine [] ≡ Admitted.refused malformed)
           × ((admit 60 as-stored mine (d1 ∷ end ∷ []) ≡ Admitted.refused malformed)
           × ((admit 60 as-stored mine (text (1 ∷ counting-version ∷ p ∷ 7 ∷ 1 ∷ 3 ∷ 0 ∷ [])) ≡ Admitted.refused malformed)
           × ((admit 60 as-stored mine (text (1 ∷ counting-version ∷ p ∷ 7 ∷ 1 ∷ [])) ≡ Admitted.refused malformed)
           × ((admit 60 as-stored mine (d0 ∷ save mine 1 3) ≡ Admitted.refused malformed)
           × (admit 60 as-stored mine (save mine 1 3 ++ end ∷ []) ≡ Admitted.refused malformed)))))
not-a-text = refl , (refl , (refl , (refl , (refl , refl))))

-- 3 transitions, and the check number of 4. In range, and refused all the same.
a-digit-changed : admit 60 as-stored mine (write (1 ∷ counting-version ∷ p ∷ 7 ∷ 1 ∷ 3 ∷ closing (run 0 (write (1 ∷ counting-version ∷ p ∷ 7 ∷ 1 ∷ 4 ∷ []))) ∷ [])) ≡ Admitted.refused damaged
a-digit-changed = refl

long : (admit 20 as-stored mine (save mine 1 3) ≡ Admitted.refused too-long) × (admit 0 as-stored mine [] ≡ Admitted.refused malformed)
long = refl , refl

-- The first limit of the text, or the caller's own.
first-limits : (admit 60 (exactly 1) mine (save mine 1 3) ≡ admitted 1 3) × ((admit 60 (exactly 2) mine (save mine 1 3) ≡ Admitted.refused other-first) × (admit 60 as-stored mine (save mine 2 3) ≡ admitted 2 3))
first-limits = refl , (refl , refl)

------------------------------------------------------------------------
-- Going on

seen-by : {q : Small} → Opened small q → List Event → Maybe (List (Shown Nat))
seen-by (refused _) es = nothing
seen-by (opened r)  es = just (shows small es r)

-- Another place in range has a text of its own, and nobody can tell from it that it isn't
-- the client's (CA22B). It is opened.
in-range-but-different : admit 60 as-stored mine (save mine 1 6) ≡ admitted 1 6
in-range-but-different = refl

from-number-of : Nat → Running small the-deep
from-number-of T = from-number small-tree 1 the-deep list T with-first 1

opaque
  unfolding more-countedᶜ from-list more-counted

  -- One answer, then the text; and from the text the other answer, on each store.
  first-page : (shows small (page (1 answers-within 9) ∷ []) (from-the-start small the-deep 1 list) ≡ answered (2 ∷ []) 3 cut ∷ [])
             × (text-of small (after small (page (1 answers-within 9) ∷ []) (from-the-start small the-deep 1 list)) ≡ just (save mine 1 3))
  first-page = refl , refl
  then-the-other : (seen-by (open-text small 60 as-stored the-deep list (save mine 1 3)) (allow 2 ∷ allow 9 ∷ page (9 answers-within 9) ∷ []) ≡ just (missing 1 ∷ there ∷ answered (1 ∷ []) 9 exhausted ∷ []))
                 × (seen-by (open-text small 60 (exactly 1) the-deep compressed (save mine 1 3)) (allow 9 ∷ page (9 answers-within 9) ∷ []) ≡ just (there ∷ answered (1 ∷ []) 9 exhausted ∷ []))
  then-the-other = refl , refl

  -- Moves between the stores, also twice and in the middle of a check.
  moves : seen-by (open-text small 60 as-stored the-deep list (save mine 1 3)) (allow 2 ∷ move-to compressed ∷ allow 9 ∷ move-to list ∷ move-to compressed ∷ allow 9 ∷ page (1 answers-within 9) ∷ [])
        ≡ just (missing 1 ∷ missing 3 ∷ there ∷ missing 3 ∷ missing 3 ∷ there ∷ answered (1 ∷ []) 8 cut ∷ [])
  moves = refl

  -- One past the end. The text is right, and the search refuses it, and no page is shown.
  overrun-by-one : seen-by (open-text small 60 as-stored the-deep list (save mine 1 10)) (page (1 answers-within 9) ∷ allow 8 ∷ allow 1 ∷ page (1 answers-within 9) ∷ []) ≡ just (missing 10 ∷ missing 2 ∷ no-such-number ∷ no-such-number ∷ [])
  overrun-by-one = refl

  -- No text while a number is checked, or after it was refused.
  no-text : (text-of small (after small (allow 2 ∷ []) (from-number-of 3)) ≡ nothing) × ((text-of small (after small (allow 3 ∷ []) (from-number-of 3)) ≡ just (save mine 1 3)) × (text-of small (after small (allow 99 ∷ []) (from-number-of 10)) ≡ nothing))
  no-text = refl , (refl , refl)
