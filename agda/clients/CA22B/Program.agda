{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22B, a compiled client. Each line of its input is one request, and gives one line.
-- A query is four numbers: 1 n 0 0, or 2 t b c, or 3 t b c. A text is written with the ten
-- digits and a point for `end`.
--
--   s <query> <first> <number>       the text that is stored
--   h <query> <first> <k> <q> ...    the text after these requests, k answers within q each,
--                                    and what a client sees now and later
--   a <limit> <query> <text>         only the refusal, or the first limit and the number
--   o <limit> <query> <text>         goes on: the answers so far and the status
--   l <limit> <query> <text>         also the answers that come later
--
-- What runs is `reopen` itself, with CA20J's `resume`.
module CA22B.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (nat; _⊗_)
open import Asking using (number; showValue; _&_)
open import CA10F.Program using (showStatus)
open import CA11J.Rounds
open import CA19J.Runs using (spent)
open import CA22B.Text
open import CA22B.Header hiding (number; query)
open import CA22B.Reopen
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

shown : (q : Query) → List (Answer q) → String
shown q []       = ""
shown q (v ∷ vs) = value q v & " " & shown q vs
  where
  value : (q : Query) → Answer q → String
  value (up-to _)       = showValue nat
  value (payment _ _ _) = showValue (nat ⊗ nat)
  value (redrawn _ _ _) = showValue (nat ⊗ nat)

letter : Symbol → Char
letter d0 = '0'
letter d1 = '1'
letter d2 = '2'
letter d3 = '3'
letter d4 = '4'
letter d5 = '5'
letter d6 = '6'
letter d7 = '7'
letter d8 = '8'
letter d9 = '9'
letter end = '.'

symbol-of : Char → Maybe Symbol
symbol-of '0' = just d0
symbol-of '1' = just d1
symbol-of '2' = just d2
symbol-of '3' = just d3
symbol-of '4' = just d4
symbol-of '5' = just d5
symbol-of '6' = just d6
symbol-of '7' = just d7
symbol-of '8' = just d8
symbol-of '9' = just d9
symbol-of '.' = just end
symbol-of _   = nothing

letters : List Symbol → List Char
letters []       = []
letters (c ∷ cs) = letter c ∷ letters cs

-- At most so many characters are looked at.
symbols : Nat → List Char → Maybe (List Symbol)
symbols zero    cs       = just []
symbols (suc n) []       = just []
symbols (suc n) (c ∷ cs) = joined (symbol-of c) (symbols n cs)
  where
  joined : Maybe Symbol → Maybe (List Symbol) → Maybe (List Symbol)
  joined (just s) (just ss) = just (s ∷ ss)
  joined _        _         = nothing

reason : Refusal → String
reason too-long      = "too long"
reason malformed     = "malformed"
reason other-order   = "other order"
reason other-version = "other version"
reason other-query   = "other query"

plenty : Nat
plenty = 1000000

now later : (q : Query) → List (Answer q) × Session (Answer q) → String
now   q (vs , y) = shown q vs & showStatus (state-of y)
later q (vs , y) = now q (vs , y) & " ; " & now q (more (plenty answers-within plenty) y)

opened : (q : Query) → (List (Answer q) × Session (Answer q) → String) → Opened (Answer q) → String
opened q say (refused r)  = reason r
opened q say out-of-range = "out of range"
opened q say (going-on r) = say r

said : Admitted → String
said (refused r)    = reason r
said (admitted f T) = "admitted " & primShowNat f & " " & primShowNat T

query : Nat → Nat → Nat → Nat → Maybe Query
query 1 n 0 0 = just (up-to n)
query 2 t b c = just (payment t b c)
query 3 t b c = just (redrawn t b c)
query _ _ _ _ = nothing

none : String
none = "not a request"

-- The requests of a history.
requests : List Nat → List Request
requests (k ∷ q ∷ ns) = (k answers-within q) ∷ requests ns
requests _            = []

history : (q : Query) (first : Nat) → List Request → String
history q first rs = primStringFromList (letters (save q first (spent rs (by-rounds first (tree q))))) & " " & later q (serve rs (by-rounds first (tree q)))

with-text : Char → (limit : Nat) → Query → Maybe (List Symbol) → String
with-text 'a' limit q (just cs) = said (admit limit q cs)
with-text 'o' limit q (just cs) = opened q (now q) (reopen limit q cs)
with-text 'l' limit q (just cs) = opened q (later q) (reopen limit q cs)
with-text _   limit q (just cs) = none
with-text _   limit q nothing   = "no text"

-- The numbers that a request begins with, each with a blank after it, and the rest.
numbers : Nat → List Char → List Nat × List Char
numbers zero    cs = [] , cs
numbers (suc k) cs with number cs
... | just (n , ' ' ∷ ds) = let ns , es = numbers k ds in (n ∷ ns) , es
... | just (n , [])       = (n ∷ []) , []
... | _                   = [] , cs

perform : Char → List Nat × List Char → String
perform 's' (x ∷ n ∷ b ∷ c ∷ f ∷ T ∷ [] , []) with query x n b c
... | just q  = primStringFromList (letters (save q f T))
... | nothing = none
perform 'h' (x ∷ n ∷ b ∷ c ∷ f ∷ rs , []) with query x n b c
... | just q  = history q f (requests rs)
... | nothing = none
perform w (limit ∷ x ∷ n ∷ b ∷ c ∷ [] , cs) with query x n b c
... | just q  = with-text w limit q (symbols (suc limit) cs)
... | nothing = none
perform _ _ = none

line : List Char → String
line ('s' ∷ ' ' ∷ cs) = perform 's' (numbers 6 cs)
line ('h' ∷ ' ' ∷ cs) = perform 'h' (numbers 100 cs)
line (w ∷ ' ' ∷ cs)   = perform w (numbers 5 cs)
line _                = none

program : String → String
program input = each [] (primStringToList input)
  where
  reversed : List Char → List Char → List Char
  reversed []       ds = ds
  reversed (c ∷ cs) ds = reversed cs (c ∷ ds)
  each : List Char → List Char → String
  each so-far []          = ""
  each so-far ('\n' ∷ cs) = line (reversed so-far []) & "\n" & each [] cs
  each so-far (c ∷ cs)    = each (c ∷ so-far) cs
