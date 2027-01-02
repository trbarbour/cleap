{-# OPTIONS --safe --cubical-compatible #-}

-- Private executable support. LF framing and bounded retention are in Main.
module CA39O.Program where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)
open import Asking using (_&_ ; number)
open import CA22M.Program using (codes ; only)
open import CA21D.Reading as Model using (read)
open import CA11F.Machine using (length)
open import CA38O.Check
open import CA38O.Program using (limits-of ; passed ; named)
open import CA39O.Stream

data Session : Set where
  invalid : Session
  request : Char → Nat → Nat → Cursor → Session

begin : String → Session
begin h with limits-of (primStringToList h)
... | just (t , l , d) = request t l d (start l)
... | nothing = invalid

keep : Session → Nat
keep (request 'g' l _ (live _ _)) = l
keep (request 'p' l _ (live _ _)) = l
keep _ = 0

push : Session → String → Session
push invalid _ = invalid
push (request t l d q) s with feed d q (codes (primStringToList s))
... | draining = request t l d draining
... | live n st = request t l d (live n st)

-- Compare the CA38O value definition on one word to the actual parser.
show : Maybe Nat → String
show nothing = "-"
show (just n) = primShowNat n

probe : List Char → String
probe w = by (read (length cs) cs) & " " & show (only (number w)) & "\n"
  where
  cs = codes w
  by : Model.Read → String
  by (Model.number n) = primShowNat n
  by _ = "-"

-- p uses a one-byte task followed by one word and only probes fine lines.
respond : Session → String → String
respond (request 'g' _ d q) s = passed (finish d q) s
respond (request 'v' _ d q) _ = named (finish d q)
respond (request 'p' _ d q) s with finish d q
... | fine with primStringToList s
...   | 'p' ∷ ' ' ∷ w = probe w
...   | _ = "no word\n"
respond (request 'p' _ d q) s | too-long = named too-long
respond (request 'p' _ d q) s | malformed = named malformed
respond (request 'p' _ d q) s | too-many-digits = named too-many-digits
respond _ _ = "no limits\n"
