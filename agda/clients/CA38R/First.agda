{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38R, what computes: CA38K's two best ways to come to a direct count, each with CA38D's cap or without it, and with one credit for everything.
--
--   at-once        CA37G's direct count of all blocks, with nothing before it. CA38K found it best for the number itself
--   client-first   CA35S's client with the whole credit, and then direct counting region by region with what it leaves. Best for limits if the credit is small
--
-- With the cap the upper limit is cut to 2^j once, before direct counting begins. CA38D proves that a later cut has nothing left to do. Without it, both
-- are CA38K's own policies (`Right.as-before`).
module CA38R.First where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest)
open import CA30R.Spend using (Question)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (Choice)
open import CA36D.Client using (module Regional)
open import CA36R.After using (each-question)
open import CA37G.Packed using (Member ; State ; begin ; total ; turn ; members)
open import CA37R.Parts using (Count ; begun ; direct)
open import CA38D.Cap using (below)
open import CA38K.First public using (Outcome ; in-one ; handed ; alone ; summed ; limits-at ; spent)

private variable
  j n : Nat

data Way : Set where
  at-once client-first : Way

data Cap : Set where
  with-cap without : Cap

cut : Cap → (j high : Nat) → Nat
cut with-cap j h = below j h
cut without  j h = h

cut-limits : Cap → Nat → Limits → Limits
cut-limits c j k = from-to (lowest k) (cut c j (highest k))

-- All blocks together, if nothing is known: at least 0, and at most what they show one by one
from-members : Cap → List (Member {j}) → State {j}
from-members {j} c ms = begin 0 (cut c j (total ms)) ms

module Run (which : {m : Nat} → Choice m) (as : Family (Block j) n) (ns : Family Nat n) (zs : Hints n) (period : Maybe Nat) where
  module Client = Regional which 0 joint tuples as ns upper-first period

  asked : Client.State → List (Question n)
  asked s = each-question (Client.paid s)

  -- The client with this credit
  ordinarily : Nat → Client.State
  ordinarily a = fst (Client.spend a (Client.opening zs 0))

  -- What the regions begin with
  begins : Cap → Ledger n → Limits → Count j
  begins c t k = begun which as ns t (cut-limits c j k)

  handed-over : Cap → (total : Nat) → Client.State → Outcome j n
  handed-over c a s = handed (asked s) (Client.its-ledger s) (direct (a - size (Client.paid s)) (begins c (Client.its-ledger s) (Client.limits s)))

  run : Way → Cap → (credit : Nat) → Outcome j n
  run at-once      c a = in-one (turn a (from-members c (members as)))
  run client-first c a = handed-over c a (ordinarily a)
