{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34I, the guide's own requests by computation, and wrong ways beside them. The text is
-- made here by the first search, so no print of a program is written out.
module CA34I.Controls where

open import Kics.Base
open import Agda.Builtin.String using (String; primStringToList)
open import Asking using (_&_)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Event; allow; page)
open import CA22M.Program using (words)
open import Saved.Coins using (Coins; coins; payment; redrawn)
open import Saved.Header using (Owner; owner; as-stored; save)
open import Saved.Opening
open import Saved.OpeningRight using (after)
open import Saved.Replies
open import Saved.Driver
open import Saved.Program using (coin-client)
open import CA34I.Connector

one : Event
one = page (1 answers-within 99)

------------------------------------------------------------------------
-- The connector problem of the guide: one page, then its text in another search

first-part : Running fills (fill 4 4 2)
first-part = after fills (one ∷ []) (from-the-start fills (fill 4 4 2) 0 list)

text : List Symbol
text = save (owner-of fills (fill 4 4 2)) 0 30

opaque
  unfolding more-counted more-countedᶜ from-list

  it-is-its-text : text-of fills first-part ≡ just text
  it-is-its-text = refl

again : Fill → List Symbol → List Event → String
again q s es = written fill-client (reply fills (go-on list 90 as-stored q s es))

-- 30 transitions are enough, in one call or in three, and what follows is what would have followed.
opaque
  unfolding more-counted more-countedᶜ from-list

  enough : again (fill 4 4 2) text (allow 30 ∷ one ∷ one ∷ []) ≡ "there\n" & all-told fill-client (run-on fills (one ∷ one ∷ []) first-part)
  enough = refl

opaque
  unfolding more-counted more-countedᶜ from-list

  in-three : again (fill 4 4 2) text (allow 7 ∷ allow 20 ∷ allow 3 ∷ one ∷ []) ≡ "missing 23\nmissing 3\nthere\n" & all-told fill-client (run-on fills (one ∷ []) first-part)
  in-three = refl

opaque
  unfolding more-counted more-countedᶜ from-list

  too-few : again (fill 4 4 2) text (allow 20 ∷ []) ≡ "missing 10\nno text\n"
  too-few = refl

-- A page doesn't make up for the calls.
no-calls : again (fill 4 4 2) text (one ∷ []) ≡ "missing 30\nno text\n"
no-calls = refl

another-query : again (fill 5 4 2) text (allow 30 ∷ one ∷ []) ≡ "other query\n"
another-query = refl

-- The same numbers, of a program with another print
changed : List Symbol
changed = save (owner (suc (Owner.program (owner-of fills (fill 4 4 2)))) (4 ∷ 4 ∷ 2 ∷ [])) 0 30

another-program : again (fill 4 4 2) changed (allow 30 ∷ one ∷ []) ≡ "other program\n"
another-program = refl

-- The end moved by one number, and the old check number kept
cut-short : List Symbol → List Symbol
cut-short []           = []
cut-short (_ ∷ [])     = []
cut-short (c ∷ d ∷ cs) = c ∷ cut-short (d ∷ cs)

damaged : again (fill 4 4 2) (cut-short text) (allow 30 ∷ []) ≡ "malformed\n"
damaged = refl

------------------------------------------------------------------------
-- The coins, from words, on the other store

coin-words : String → String
coin-words s = perform whole-form coin-client (words (primStringToList s))

opaque
  unfolding more-counted more-countedᶜ from-list

  paid : coin-words "n c 1 4 4 2 0 p1,99" ≡ "4,0 | 20 cut\n" & stored coin-client (just (save (owner-of coins (payment 4 4 2)) 0 20))
  paid = refl

refusals : (coin-words "n x 1 4 4 2 0" ≡ "not a request\n") × (coin-words "n l 3 4 4 2 0" ≡ "not a request\n") × (coin-words "n l 1 4 4 2" ≡ "not a request\n") × (coin-words "" ≡ "not a request\n")
refusals = refl , refl , refl , refl

-- The guide's client has no request `a`, and the same words are a request of the coins.
only-if-asked : (perform (short-form 90) fill-client (words (primStringToList "a 4 4 2 1.")) ≡ "not a request\n") × (coin-words "a 90 - 1 4 4 2 1." ≡ "malformed\n")
only-if-asked = refl , refl

------------------------------------------------------------------------
-- The width must be that of each query. test/refused/CA34I/OneShort.agda says 3 for the coins.

four : (q : Coins) → length (Queries.numbers coins q) ≡ 4
four (payment _ _ _) = refl
four (redrawn _ _ _) = refl
