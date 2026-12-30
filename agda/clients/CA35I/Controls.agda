{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35I, closed cases as text: requests of the bundle queries, by computation. The rows
-- were worked out by hand. For b = 1, t = 4 and c = 1 there are two: (0,1) with x = y = 0 and
-- z = 1, and (2,0) with x = y = 1 and z = 0. The numbers of transitions are Agda's own.
module CA35I.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA22M.Program using (words)
open import Saved.Driver
open import Saved.Header using (save)
open import Saved.Opening using (owner-of)
open import CA35I.Bundles
open import CA35I.Changed using (changed)
open import CA35I.Program

said : String → String
said s = perform whole-form bundle-client (words (primStringToList s))

-- As the driver writes a text
shown : List Symbol → String
shown s = primStringFromList (letters s)

after-one at-end : List Symbol
after-one = save (owner-of bundles (bundle 1 4 1)) 0 20
at-end    = save (owner-of bundles (bundle 1 4 1)) 0 40

------------------------------------------------------------------------
-- 1. Never stopped, and stopped after the first row

opaque
  unfolding more-counted more-countedᶜ from-list

  never-stopped : said "n l 1 4 1 0 p1,99 p9,99" ≡ "0,1 | 20 cut\n2,0 | 40 exhausted\n" & shown at-end & "\n"
  never-stopped = refl

  stopped : said "n l 1 4 1 0 p1,99" ≡ "0,1 | 20 cut\n" & shown after-one & "\n"
  stopped = refl

  reopened : said ("o l 90 - 1 4 1 " & shown after-one & " a20 p9,99") ≡ "there\n2,0 | 40 exhausted\n" & shown at-end & "\n"
  reopened = refl

-- On the other store, with the transitions in two calls
opaque
  unfolding more-counted more-countedᶜ from-list

  in-calls : said ("o c 90 - 1 4 1 " & shown after-one & " a13 a7 p9,99") ≡ "missing 7\nthere\n2,0 | 40 exhausted\n" & shown at-end & "\n"
  in-calls = refl

-- A page that the quota cuts: no row yet, and the text of that place goes on to both.
opaque
  unfolding more-counted more-countedᶜ from-list

  cut-page : said "n l 1 4 1 0 p9,10" ≡ "| 10 cut\n" & shown (save (owner-of bundles (bundle 1 4 1)) 0 10) & "\n"
  cut-page = refl

  from-the-cut : said ("o l 90 - 1 4 1 " & shown (save (owner-of bundles (bundle 1 4 1)) 0 10) & " a10 p9,99") ≡ "there\n0,1 2,0 | 40 exhausted\n" & shown at-end & "\n"
  from-the-cut = refl

------------------------------------------------------------------------
-- 2. What isn't taken

-- One transition less than the text says. test/refused/CA35I/OneCallShort.agda claims more.
opaque
  unfolding more-counted more-countedᶜ from-list

  one-short : said ("o l 90 - 1 4 1 " & shown after-one & " a19 p9,99") ≡ "missing 1\nmissing 1\nno text\n"
  one-short = refl

-- Another bound of x, another target, another bound of z. test/refused/CA35I/WiderBound.agda
-- claims that a search with a wider bound goes on.
other-numbers : (said ("o l 90 - 2 4 1 " & shown after-one & " a20 p9,99") ≡ "other query\n")
              × (said ("o l 90 - 1 5 1 " & shown after-one & " a20 p9,99") ≡ "other query\n")
              × (said ("o l 90 - 1 4 0 " & shown after-one & " a20 p9,99") ≡ "other query\n")
other-numbers = refl , refl , refl

-- The changed program's text for the same numbers
another-program : said ("o l 90 - 1 4 1 " & shown (save (owner-of changed (bundle 1 4 1)) 0 20) & " a20 p9,99") ≡ "other program\n"
another-program = refl

------------------------------------------------------------------------
-- 3. The numbers of a query. test/refused/CA35I/ForgottenBound.agda leaves out c.

all-three : (b t c b′ t′ c′ : Nat) → numbers-of (bundle b t c) ≡ numbers-of (bundle b′ t′ c′) → bundle b t c ≡ bundle b′ t′ c′
all-three b t c b′ t′ c′ e = cong (λ { (b ∷ t ∷ c ∷ _) → bundle b t c ; _ → bundle b t c }) e
