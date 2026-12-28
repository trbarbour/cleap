{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32I, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified
-- core doesn't import it. A line is a letter and then texts, each behind a space. A text has the digits,
-- and a point for `end`. A number is a text too, and a REQUEST is a saved text whose place is empty:
--   s q R      the text after q answers of the request R, or "done"
--   r k R T    the status of what is behind the block of T, and k answers from there for the request R; or the refusal
--   z q k R    the same without a text: from the start, and q answers are passed over; or "done"
--   x k R T    wrong on purpose: `r`, but the plan of T isn't compared, as with CA31I's slip
--   d T        reads T and writes it again
module CA32I.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut)
open import CA12D.Program using (lines)
open import CA22B.Program using (letters ; symbol-of)
open import CA22B.Text using (Symbol ; read)
open import CA30I.Reader using (shown ; after)
open import CA31I.Exact using (state-at)
open import CA31I.Place using (slip ; still ; admit)
open import CA32I.Codec using (_then_)
open import CA32I.Saved
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primStringFromList)

-- The parts between spaces
parts : List Char → List (List Char)
parts []         = [] ∷ []
parts (' ' ∷ cs) = [] ∷ parts cs
parts (c ∷ cs)   = longer (parts cs)
  where
  longer : List (List Char) → List (List Char)
  longer []       = (c ∷ []) ∷ []
  longer (w ∷ ws) = (c ∷ w) ∷ ws

text : List Char → Maybe (List Symbol)
text []       = just []
text (c ∷ cs) = symbol-of c then λ s → text cs then λ ss → just (s ∷ ss)

texts : List (List Char) → Maybe (List (List Symbol))
texts []       = just []
texts (w ∷ ws) = text w then λ t → texts ws then λ ts → just (t ∷ ts)

number : List Symbol → Maybe Nat
number t = by (read t)
  where
  by : List Nat → Maybe Nat
  by (n ∷ []) = just n
  by _        = nothing

bits : List Bool → String
bits []           = "."
bits (true ∷ bs)  = "1" & bits bs
bits (false ∷ bs) = "0" & bits bs

letter : Status → String
letter exhausted = "e "
letter cut       = "c "

refusal : Refusal → String
refusal malformed     = "malformed\n"
refusal other-version = "other version\n"
refusal other-plan    = "other plan\n"
refusal other-run     = "other run\n"
refusal no-such-place = "no such place\n"

module _ (c : Code) (f : Nat) (δ : Decisions) where

  printed : Nat → Here c f δ → String
  printed k s = letter (still f s) & answers k (just s)
    where
    answers : Nat → Maybe (Here c f δ) → String
    answers zero    _        = "\n"
    answers (suc k) nothing  = "\n"
    answers (suc k) (just s) = bits (shown f s) & answers k (after f s)

module _ (k : Nat) (c : Code) (f : Nat) (δ : Decisions) where

  either : Refusal ⊎ Here c f δ → String
  either (inl r) = refusal r
  either (inr s) = printed c f δ k s

  maybe : Maybe (Here c f δ) → String
  maybe nothing  = "done\n"
  maybe (just s) = printed c f δ k s

  -- Everything but the plan is compared.
  careless : Maybe Saved → Refusal ⊎ Here c f δ
  careless nothing              = inl malformed
  careless (just (saved v _ z)) = arrived c f δ (admit f δ (meaning c) z)

line : List Char → String
line [] = ""
line cs = by (parts cs)
  where
  no : String
  no = "not a request\n"
  said : Maybe String → String
  said nothing  = no
  said (just s) = s
  storing : Nat → Saved → Maybe String
  storing q (saved _ c (slip f δ _ _)) = just (by (state-at f δ (meaning c) q))
    where
    by : Maybe (Here c f δ) → String
    by nothing  = "done\n"
    by (just s) = primStringFromList (letters (store c f δ s)) & "\n"
  restoring carelessly : Nat → List Symbol → Saved → Maybe String
  restoring  k t (saved _ c (slip f δ _ _)) = just (either k c f δ (restore c f δ t))
  carelessly k t (saved _ c (slip f δ _ _)) = just (either k c f δ (careless k c f δ (decode t)))
  passing : Nat → Nat → Saved → Maybe String
  passing q k (saved _ c (slip f δ _ _)) = just (maybe k c f δ (state-at f δ (meaning c) q))
  again : Maybe Saved → String
  again nothing  = "malformed\n"
  again (just s) = primStringFromList (letters (encode s)) & "\n"
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('s' ∷ []) (just (q ∷ r ∷ []))     = said (number q then λ q → decode r then storing q)
  answer ('r' ∷ []) (just (k ∷ r ∷ t ∷ [])) = said (number k then λ k → decode r then restoring k t)
  answer ('x' ∷ []) (just (k ∷ r ∷ t ∷ [])) = said (number k then λ k → decode r then carelessly k t)
  answer ('z' ∷ []) (just (q ∷ k ∷ r ∷ [])) = said (number q then λ q → number k then λ k → decode r then passing q k)
  answer ('d' ∷ []) (just (t ∷ []))         = again (decode t)
  answer _          _                       = no
  by : List (List Char) → String
  by []       = no
  by (e ∷ ws) = answer e (texts ws)

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
