{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14G, EXECUTABLE SUPPORT: the measured program, as a function from a request to
-- what is printed. It imports Agda.Builtin.Strict, so no module of the verified core may
-- import it. A request is `<engine><growth><member><demand> <p> <h> <n> <g> <k> <q>`:
--
--   engine  d CA11F's machine, depth first with fuel n
--           k keeps what waits   r begins again on the same tree   b begins again and has the tree built anew
--   growth  c each limit is g + 1 above the last   e the step doubles, so 1, 2, 4, 8 for n = 1 and g = 0
--   member  t `triangle p`   u `upTo p`   i two independent numbers up to p (generated; h is ignored)
--           c a number up to p, drawn after h calls (generated)
--           h `hidden p h`   f `flood p` (written by hand)
--   demand  v status, how many answers, their sum
--           r every answer in order, with `;` between rounds
--           s how many rounds, transitions, and the most that is pending or waits at once
--   n, g    the first limit, and the step
--   k       stop when there are so many answers; 0 for all
--   q       transitions between two looks at the answers
--
-- All engines run through the same loop. No proof is imported.
module CA14G.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; _&_)
import CA10F.Workload as W
open import CA10F.Program using (totals; showStatus)
open import CA11C.Deep using (calls-tree)
open import CA11F.Machine as F using (length)
open import CA14G.Machine
open import CA14G.Workloads
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_<_)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

record Work : Set where
  constructor work
  field
    ty   : Ty
    tree : Nat → Nat → Tree (Val ty)

works : Char → Maybe Work
works 't' = just (work _ λ p _ → W.tree W.full p)
works 'u' = just (work _ λ p _ → W.tree W.chain p)
works 'i' = just (work _ λ p _ → W.tree W.independent p)
works 'c' = just (work nat λ p h → calls-tree p h)
works 'h' = just (work nat λ p h → hidden p h [])
works 'f' = just (work nat λ p _ → flood p [])
works _   = nothing

------------------------------------------------------------------------
-- What the loop needs of a machine

data Now : Set where
  going over : Now
  ended      : Status → Now

record Engine (A : Set) : Set₁ where
  field
    State   : Set
    resume  : Nat → State → State
    collect : State → List A × State
    now     : State → Now
    next    : State → State           -- a new round, when this one is over
    held    : State → Nat             -- subtrees that are pending or wait

grown : Bool → Nat → Nat
grown false g = g
grown true  g = suc (g + g)

module _ {A : Set} (doubling : Bool) where

  depth-first : Engine A
  depth-first = record
    { State = F.State A ; resume = F.resume ; collect = F.collect ; now = look ; next = λ σ → σ ; held = F.pending }
    where
    look : F.State A → Now
    look (F.state _ s [])      = ended s
    look (F.state _ _ (_ ∷ _)) = going

  keeps : Engine A
  keeps = record
    { State = Keep.Search A
    ; resume = λ q s → onwards (Keep.gap s) (Keep.resume q (Keep.now′ s))
    ; collect = λ s → out (Keep.gap s) (Keep.collect (Keep.now′ s))
    ; now = λ s → look (Keep.now′ s)
    ; next = λ s → onwards (grown doubling (Keep.gap s)) (Keep.raise (Keep.gap s) (Keep.now′ s))
    ; held = λ s → length (Keep.now (Keep.now′ s)) + length (Keep.later (Keep.now′ s)) }
    where
    onwards : Nat → Keep.State A → Keep.Search A
    onwards g σ = primForce g λ g → primForce σ λ σ → Keep.search′ g σ
    out : Nat → List A × Keep.State A → List A × Keep.Search A
    out g (vs , σ) = vs , Keep.search′ g σ
    look : Keep.State A → Now
    look (Keep.state _ [] [])      = ended exhausted
    look (Keep.state _ [] (_ ∷ _)) = over
    look (Keep.state _ (_ ∷ _) _)  = going

  -- The tree is given anew for each round. `size` is kept in the state, so that a compiler
  -- can't see that the same tree is built each time.
  record Repeating : Set where
    constructor repeating
    field
      limit gap size : Nat
      state          : Again.State A
  open Repeating

  repeats : (Nat → Tree A) → Engine A
  repeats build = record
    { State = Repeating
    ; resume = λ q s → along s (Again.resume q (state s))
    ; collect = λ s → out s
    ; now = λ s → look (state s)
    ; next = λ s → primForce (limit s + suc (gap s)) λ m → primForce (grown doubling (gap s)) λ g →
                   repeating m g (size s) (Again.restart (limit s) (gap s) [] (build (size s)))
    ; held = λ s → length (Again.frontier (state s)) }
    where
    along : Repeating → Again.State A → Repeating
    along (repeating n g p _) σ = primForce σ λ σ → repeating n g p σ
    out : Repeating → List A × Repeating
    out (repeating n g p (Again.state vs s k)) = onto vs [] , repeating n g p (Again.state [] s k)
    look : Again.State A → Now
    look (Again.state _ exhausted []) = ended exhausted
    look (Again.state _ cut [])       = over
    look (Again.state _ _ (_ ∷ _))    = going

------------------------------------------------------------------------
-- The loop. Its own bound is larger than the number of slices of any run here.

many : Nat
many = 1000000000000000

larger : Nat → Nat → Nat
larger a b with a < b
... | true  = b
... | false = a

showTotals : Status → Nat → Nat → String
showTotals s count sum = showStatus s & " " & primShowNat count & " " & primShowNat sum & "\n"

module Loops (τ : Ty) (e : Engine (Val τ)) (k q : Nat) where
  open Engine e

  -- Whether there are as many answers as were asked for
  enough : Nat → Bool
  enough count = reached k
    where
    reached : Nat → Bool
    reached zero     = false
    reached (suc k′) = k′ < count

  values : Nat → State → Nat → Nat → String
  values zero    σ count sum = "too many slices\n"
  values (suc m) σ count sum with collect (resume q σ)
  ... | vs , ρ with totals τ vs count sum
  ...   | count′ , sum′ with enough count′ | now ρ
  ...     | true  | _       = "enough " & primShowNat count′ & " " & primShowNat sum′ & "\n"
  ...     | false | ended s = showTotals s count′ sum′
  ...     | false | going   = values m ρ count′ sum′
  ...     | false | over    = values m (next ρ) count′ sum′

  render : Nat → State → Nat → String
  render zero    σ count = "too many slices\n"
  render (suc m) σ count with collect (resume q σ)
  ... | vs , ρ with enough (count + length vs) | now ρ
  ...   | true  | _       = all vs & "enough\n"
    where
    all : List (Val τ) → String
    all []       = ""
    all (v ∷ vs) = showValue τ v & " " & all vs
  ...   | false | w       = all vs & after w
    where
    all : List (Val τ) → String
    all []       = ""
    all (v ∷ vs) = showValue τ v & " " & all vs
    after : Now → String
    after (ended s) = showStatus s & "\n"
    after going     = render m ρ (count + length vs)
    after over      = "; " & render m (next ρ) (count + length vs)

  -- With q = 1 each step is one transition, and each state is looked at.
  steps : Nat → State → (rounds done most count : Nat) → String
  steps zero    σ rounds done most count = "too many slices\n"
  steps (suc m) σ rounds done most count with collect (resume q σ)
  ... | vs , ρ = primForce (suc done) λ done′ → primForce (larger most (held ρ)) λ most′ → primForce (count + length vs) λ count′ → go (enough count′) (now ρ) done′ most′ count′
    where
    show : Nat → Nat → String
    show done′ most′ = primShowNat rounds & " " & primShowNat done′ & " " & primShowNat most′ & "\n"
    go : Bool → Now → (done′ most′ count′ : Nat) → String
    go true  _         done′ most′ count′ = show done′ most′
    go false (ended _) done′ most′ count′ = show done′ most′
    go false going     done′ most′ count′ = steps m ρ rounds done′ most′ count′
    go false over      done′ most′ count′ = primForce (suc rounds) λ rounds′ → steps m (next ρ) rounds′ done′ most′ count′

  perform : Char → State → String
  perform 'v' σ = values many σ 0 0
  perform 'r' σ = render many σ 0
  perform 's' σ = steps many σ 1 0 0 0
  perform _   σ = "not a request\n"

begin : Char → Bool → Char → (τ : Ty) → (Nat → Nat → Tree (Val τ)) → (p h n g k q : Nat) → String
begin 'd' e d τ t p h n g k q = Loops.perform τ (depth-first e) k q d (F.start n [] (t p h))
begin 'k' e d τ t p h n g k q = Loops.perform τ (keeps e) k q d (Keep.search′ g (Keep.start n [] (t p h)))
begin 'r' e d τ t p h n g k q = shareᴸ (t p h) λ x → Loops.perform τ (repeats e λ _ → x) k q d (repeating n g p (Again.start n [] x))
begin 'b' e d τ t p h n g k q = Loops.perform τ (repeats e λ p′ → t p′ h) k q d (repeating n g p (Again.start n [] (t p h)))
begin _   e d τ t p h n g k q = "not a request\n"

growth : Char → Maybe Bool
growth 'c' = just false
growth 'e' = just true
growth _   = nothing

numbers : Nat → List Char → Maybe (List Nat)
numbers zero    cs with last cs
... | just n  = just (n ∷ [])
... | nothing = nothing
numbers (suc m) cs with number cs
... | just (n , ' ' ∷ ds) = more (numbers m ds)
  where
  more : Maybe (List Nat) → Maybe (List Nat)
  more (just ns) = just (n ∷ ns)
  more nothing   = nothing
... | _ = nothing

program : String → String
program input = read (primStringToList input)
  where
  -- A slice of zero transitions would never end.
  go : Char → Char → Char → Char → Maybe (List Nat) → String
  go e w m d (just (p ∷ h ∷ n ∷ g ∷ k ∷ suc q ∷ [])) with growth w | works m
  ... | just grows | just (work τ t) = begin e grows d τ t p h n g k (suc q)
  ... | _          | _               = "not a request\n"
  go _ _ _ _ _ = "not a request\n"

  read : List Char → String
  read (e ∷ w ∷ m ∷ d ∷ ' ' ∷ cs) = go e w m d (numbers 5 cs)
  read _                          = "not a request\n"
