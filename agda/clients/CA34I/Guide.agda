{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34I, the reference for the connector problem: part 3 of `StockSaved` in step 7 of
-- doc/GETTING-STARTED-AGDA.md, as it is printed there. ca34i/run.py compares the lines with the guide.
module CA34I.Guide where

open import Kics.Base
open import Asking using (number; _&_)
open import CA11J.RoundsStores using (list)
open import CA22M.Client using (Event)
open import CA22M.Program using (events; only; words)
open import Saved.Header using (as-stored)
open import Saved.Opening
open import Saved.Program using (letters; symbols; reason; line)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import CA34I.Connector using (Fill; fill; fills)

-- 3. Requests: `n t b c event ...` begins, and `o t b c text event ...` goes on
text-line : {q : Fill} → Running fills q → String
text-line r with text-of fills r
... | just s  = primStringFromList (letters s) & "\n"
... | nothing = "no text\n"

run-on : {q : Fill} → List Event → Running fills q → String
run-on []       r = text-line r
run-on (e ∷ es) r with handle fills e r
... | shown and r′ = line shown & run-on es r′

query : (t b c : List Char) → Maybe Fill
query t b c with only (number t) | only (number b) | only (number c)
... | just t | just b | just c = just (fill t b c)
... | _      | _      | _      = nothing

perform : List (List Char) → String
perform (('n' ∷ []) ∷ t ∷ b ∷ c ∷ es) with query t b c | events es
... | just q | just es = run-on es (from-the-start fills q 0 list)
... | _      | _       = "not a request\n"
perform (('o' ∷ []) ∷ t ∷ b ∷ c ∷ s ∷ es) with query t b c | symbols s | events es
... | just q | just s | just es with open-text fills 90 as-stored q list s
...   | refused why = reason why
...   | opened r    = run-on es r
perform (('o' ∷ []) ∷ _) | _ | _ | _ = "not a request\n"
perform _ = "not a request\n"

reply : String → String
reply line = perform (words (primStringToList line))
