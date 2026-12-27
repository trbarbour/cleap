{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29O, what computes: a page of the answers of x + (p + 2) y = t, from an absolute
-- number on and with at most so many rows, and a check of a page that someone else made. The
-- check needs the question and the page. It makes no list and keeps nothing.
--
-- A page says three things about what follows it, and they are independent of each other: the
-- number of the next row, whether there is such a row under this fuel, and whether the search
-- has ended.
module CA29O.Page where

open import Kics.Base
open import Kics.Runtime using (Status; Outcome; answers; status)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13D.Draws using (ended)
open import CA13D.General using (size)
open import CA25M.Updates using (skip)
open import CA28K.Check using (checks; none-at; opposite; same-status)
open import Agda.Builtin.Nat using (_==_)

-- x up to b, y up to c. The rows wanted are number `start` and those after it, `most` at most.
data Question : Set where
  asks : (p t b c fuel start most : Nat) → Question

data Page : Set where
  page : (about : Question) (rows : List (Nat × Nat)) (next : Nat) (more : Bool) (end : Status) → Page

------------------------------------------------------------------------
-- What the page is meant to be: a slice of a search's answers

take : {A : Set} → Nat → List A → List A
take zero    vs       = []
take (suc n) []       = []
take (suc n) (v ∷ vs) = v ∷ take n vs

any : {A : Set} → List A → Bool
any []      = false
any (_ ∷ _) = true

cut-out : Question → Outcome (Nat × Nat) → Page
cut-out (asks p t b c fuel start most) o = page (asks p t b c fuel start most) rows next (any (skip next (answers o))) (status o)
  where
  rows : List (Nat × Nat)
  rows = take most (skip start (answers o))
  next : Nat
  next = start + size rows

------------------------------------------------------------------------
-- The check, with the first test that fails

data Refusal : Set where
  other-question : Refusal
  too-long       : Refusal
  wrong-row      : Refusal      -- a row isn't the answer with its number
  too-short      : Refusal      -- it isn't full, and there is a further row
  wrong-next     : Refusal
  wrong-more     : Refusal
  wrong-status   : Refusal

first-of : Bool → Refusal → Maybe Refusal → Maybe Refusal
first-of true  f o = o
first-of false f o = just f

same-bool : Bool → Bool → Bool
same-bool true  e = e
same-bool false e = opposite e

same-question : Question → Question → Bool
same-question (asks p t b c f s m) (asks p′ t′ b′ c′ f′ s′ m′) =
  (p == p′) && ((t == t′) && ((b == b′) && ((c == c′) && ((f == f′) && ((s == s′) && (m == m′))))))

-- At most n rows? This looks at n + 1 of them, however many there are.
fits : {A : Set} → Nat → List A → Bool
fits n       []       = true
fits zero    (_ ∷ _)  = false
fits (suc n) (_ ∷ vs) = fits n vs

-- The length comes before the rows. So the work is limited by the length that was asked for,
-- and not by what the other side sends.
verdict : Question → Page → Maybe Refusal
verdict (asks p t b c fuel start most) (page about rows next more end) = by (size rows)
  where
  by : Nat → Maybe Refusal
  by n = first-of (same-question about (asks p t b c fuel start most)) other-question
        (first-of (fits most rows) too-long
        (first-of (checks p t b c fuel start rows) wrong-row
        (first-of (next == (start + n)) wrong-next
        (first-of (same-status end (ended ((b + c) ≤ᵇ fuel))) wrong-status
        (following (none-at p t b c fuel (start + n)))))))
    where
    following : Bool → Maybe Refusal
    following none = first-of ((n == most) || none) too-short (first-of (same-bool more (opposite none)) wrong-more nothing)
