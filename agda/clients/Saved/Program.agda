{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, the coin queries as a client of Saved.Driver, and compiled. Each line of its
-- input is one request. A query is `1 t b c` or `2 t b c`. A text is written with the ten digits
-- and a point for `end`. Store and events are those of CA22M.Program.
--
--   n <store> <query> <first> <event> ...            begins a search
--   o <store> <limit> <first> <query> <text> <event> ...   opens a text
--   a <limit> <first> <query> <text>                 only the verdict on the text
--
-- `first` is a number, or in the last two a minus: then it is taken from the text. What is
-- printed is one line for each event, and then the text to store or `no text`; or the reason
-- of a refusal. No proof is imported.
module Saved.Program where

open import Kics.Base
open import Asking using (number)
open import CA22M.Client using (Shown)
open import CA22M.Program using (only)
open import Saved.Coins
import Saved.Driver as Driver
open Driver using (Client; pair; whole-form; every-line)
open Driver public using (letter; symbol-of; letters; symbols; reason; verdict; wanted; none)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String)

coin-client : Client
coin-client = record { queries = coins ; width = 4 ; fits = λ { (payment _ _ _) → refl ; (redrawn _ _ _) → refl } ; parts = pair }

program : String → String
program = every-line whole-form coin-client

-- For programs that write their own replies to these queries, or to others with pairs as answers.
values : List (Nat × Nat) → String
values = Driver.values coin-client

line : Shown (Nat × Nat) → String
line = Driver.line coin-client

query-of : (k t b c : List Char) → Maybe Coins
query-of k t b c with only (number k) | only (number t) | only (number b) | only (number c)
... | just k | just t | just b | just c = coins-of (k ∷ t ∷ b ∷ c ∷ [])
... | _      | _      | _      | _      = nothing
