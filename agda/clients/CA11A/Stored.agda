{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A, the client with CA10J's search on a trie, whose join waits, as the second provider.
module CA11A.Stored where

open import CA10A.Consumer using (provided)
open import CA10J.Agreement using (answers-by)
open import CA10J.Searches using (trie; waiting)
open import CA11A.Left using (leftmost)
open import CA11A.Requests
open import Agda.Builtin.String using (String)

stored : Provider
stored p n = provided _ (answers-by trie waiting p n)

program : String → String
program = serve leftmost stored
