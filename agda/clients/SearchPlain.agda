{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA8, the plain client: the operation alone. It imports no proof about the
-- translation, and none is compiled with it. What is proved of `find` is in
-- Search.UpTo and Search.Consumer, for this very function.
module SearchPlain where

open import Kics.Base
open import Kics.Runtime using (Outcome)
open import Meaning.Demand using (Val)
open import Search.Programs using (Query; type; result)
open import Asking
open import Agda.Builtin.String using (String)

find : (q : Query) → Nat → Outcome (Val (type q))
find = result

program : String → String
program = answerWith find
