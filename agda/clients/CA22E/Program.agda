{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22E, the program whose steps are counted, as a function from a request to what is
-- printed. A request is `<engine><plan><before> <d> <fuel> <quota>`:
--
--   engine  p  this step's page, with CA19A's rows at the blocks     b  with CA19B's
--           o  the page of CA20B's finished outcome
--           s  the page of the search's finished outcome
--           t  CA13A's stream of the tree, and `take`
--           w  what `Work` counts: looks, prices, solver calls, rows made, rows read
--   plan    f  `full d`     m  `stem d`     l  `lopsided d`     w  `wide d`     n  `lonely d`     r  `barren d`
--           c  `answer-last d`
--   before  n  nothing is decided     l, r  the first key is, as `false` or `true`
--
-- Otherwise the answers are printed, and why there are no more: `filled`, `exhausted` or `cut`.
-- `take` doesn't look past its last answer, so for `t` too a full page is `filled`.
module CA22E.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Taken ; taken ; take ; walk ; done)
open import CA19B.Plan
open import CA20B.Shared
open import CA20B.Plans
open import CA22E.Plans
open import CA22E.Prefix
open import CA22E.Work using (Cost ; cost ; charged)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

plans : Char → Maybe (Nat → Plan Nat)
plans 'f' = just λ d → full d []
plans 'm' = just λ d → stem d []
plans 'l' = just lopsided
plans 'w' = just λ d → wide d []
plans 'n' = just lonely
plans 'r' = just λ d → barren d []
plans 'c' = just answer-last
plans _   = nothing

before : Char → Maybe Decisions
before 'n' = just []
before 'l' = just (([] , false) ∷ [])
before 'r' = just (([] , true) ∷ [])
before _   = nothing

listed-then : List Nat → String → String
listed-then []       why = why & "\n"
listed-then (v ∷ vs) why = primShowNat v & " " & listed-then vs why

how : Status → String
how exhausted = "exhausted"
how cut       = "cut"

shown : Page Nat → String
shown (page vs filled)      = listed-then vs "filled"
shown (page vs (ended _ s)) = listed-then vs (how s)

shown-taken : Taken Nat → String
shown-taken (taken vs nothing)  = listed-then vs "filled"
shown-taken (taken vs (just s)) = listed-then vs (how s)

counted : Cost → String
counted (cost a b c d e) = primShowNat a & " " & primShowNat b & " " & primShowNat c & " " & primShowNat d & " " & primShowNat e & "\n"

perform : Char → (f k : Nat) → Decisions → Plan Nat → String
perform 'p' f k δ p = shown (paged rows-A k f δ p)
perform 'b' f k δ p = shown (paged rows-B k f δ p)
perform 'o' f k δ p = shown (page-of k (shared rows-A f δ p))
perform 's' f k δ p = shown (page-of k (search f δ (tree p)))
perform 't' f k δ p = shown-taken (take k (walk f δ (tree p) exhausted done))
perform 'w' f k δ p = counted (snd (charged rows-A k f δ p))
perform _   f k δ p = "not a request\n"

program : String → String
program input = request (primStringToList input)
  where
  refused : String
  refused = "not a request\n"
  three : List Char → (Nat → Nat → Nat → String) → String
  three cs use with number cs
  ... | just (d , ' ' ∷ ds) = second (number ds)
    where
    third : Nat → Maybe Nat → String
    third f (just k) = use d f k
    third f nothing  = refused
    second : Maybe (Nat × List Char) → String
    second (just (f , ' ' ∷ es)) = third f (last es)
    second _                     = refused
  ... | _ = refused
  go : Char → Maybe (Nat → Plan Nat) → Maybe Decisions → List Char → String
  go e (just make) (just δ) cs = three cs λ d f k → perform e f k δ (make d)
  go _ _           _        _  = refused
  request : List Char → String
  request (e ∷ p ∷ d ∷ ' ' ∷ cs) = go e (plans p) (before d) cs
  request _ = refused
