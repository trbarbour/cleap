{-# OPTIONS --safe --cubical-compatible #-}

-- What the measurements run (agda/ca10c): a request says what is computed, on which
-- tree, and how much of the outcome is demanded.
module CA10C.Modes where

open import Kics.Base
open import Kics.Examples using (upToᴸ)
open import Kics.Runtime
open import Kics.Types
open import Kics.Lift using (length)
open import Meaning.Demand using (nat)
open import Search.Programs using (up-to; tree; numᴸ)
open import Asking using (number; last; _&_; showOutcome)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String
open import CA10C.Count
open import CA10C.Chains
open import CA10C.Postponed using (postponed)

data Source : Set where
  query                    : Source      -- the generated query
  same fewer mix           : Source      -- `nested`: the query's words, and others
  prefixes halves scatter  : Source      -- each word by itself

data Demand : Set where
  status-only first-only spine values rendered : Demand

data Engine : Set where
  listed        : Engine      -- the baseline: `search` with its list
  later         : Engine      -- the baseline with CA10C.Postponed's join
  without-store : Engine      -- the same tree without lookups
  enumerated    : Engine      -- no tree
  numerals      : Engine      -- the query's left answers, observed one after another
  counting      : Engine      -- the instrumented model
  identifiers   : Engine      -- a family's identifiers alone

words : Source → Nat → List ID
words same    n = nested always 0 (false ∷ []) n
words fewer   n = nested sometimes 0 (false ∷ []) n
words mix     n = nested mixed 0 (false ∷ []) n
words halves  n = along half 0 n
words scatter n = along scattered 0 n
words _       n = along prefix 0 n

sizes : List ID → Nat
sizes []       = 0
sizes (i ∷ is) = length i + sizes is

sum : List Nat → Nat
sum []       = 0
sum (x ∷ xs) = x + sum xs

name : Status → String
name exhausted = "exhausted"
name cut       = "cut"

show : Demand → Outcome Nat → String
show status-only o = name (status o) & "\n"
show first-only  o = first (answers o) & "\n"
  where
  first : List Nat → String
  first []      = "none"
  first (v ∷ _) = primShowNat v
show spine       o = name (status o) & " " & primShowNat (length (answers o)) & "\n"
show values      o = name (status o) & " " & primShowNat (length (answers o)) & " " & primShowNat (sum (answers o)) & "\n"
show rendered    o = showOutcome nat o

showCounted : Counted (Outcome Nat) → String
showCounted (c , o) = primShowNat (bindings c) & " " & primShowNat (bits c) & " " & primShowNat (ends c) & " " & show values o

value : Tree Nat → Nat
value (ret v) = v
value _       = 0

observed : Natᴸ → List Nat
observed (sucᴸ m) = value (observeNat (sucᴸ m)) ∷ observed m
observed _        = 0 ∷ []

-- The identifiers of a family are made in full, and their sizes printed first, whatever
-- the search looks at. So all families pay for the same number of cells.
onFamily : (List ID → String) → List ID → String
onFamily f is = primShowNat (sizes is) & " " & f is

perform : Engine → Source → Demand → Nat → Nat → String
perform listed        query d n f = show d (search f [] (tree (up-to n)))
perform listed        s     d n f = onFamily (λ is → show d (search f [] (chain is))) (words s n)
perform later         query d n f = show d (postponed f [] (tree (up-to n)))
perform later         s     d n f = onFamily (λ is → show d (postponed f [] (chain is))) (words s n)
perform without-store query d n f = show d (unlooked f (tree (up-to n)))
perform without-store s     d n f = onFamily (λ is → show d (unlooked f (chain is))) (words s n)
perform enumerated    s     d n f = show d (countdown f n)
perform numerals      s     d n f = show d (outcome (observed (numᴸ n)) exhausted)
perform counting      query d n f = showCounted (searchᶜ f [] (tree (up-to n)))
perform counting      s     d n f = onFamily (λ is → showCounted (searchᶜ f [] (chain is))) (words s n)
perform identifiers   s     d n f = onFamily (λ _ → "\n") (words s n)

engine : Char → Maybe Engine
engine 'l' = just listed
engine 'z' = just later
engine 'u' = just without-store
engine 'e' = just enumerated
engine 'n' = just numerals
engine 'c' = just counting
engine 'i' = just identifiers
engine _   = nothing

source : Char → Maybe Source
source 'q' = just query
source 'g' = just same
source 'm' = just fewer
source 'r' = just mix
source 'p' = just prefixes
source 'h' = just halves
source 's' = just scatter
source _   = nothing

demand : Char → Maybe Demand
demand 't' = just status-only
demand 'f' = just first-only
demand 'c' = just spine
demand 'v' = just values
demand 'r' = just rendered
demand _   = nothing

budgets : List Char → Maybe (Nat × Nat)
budgets cs with number cs
... | nothing            = nothing
... | just (n , [])      = nothing
... | just (n , _ ∷ ds) with last ds
...   | nothing = nothing
...   | just f  = just (n , f)

-- For example `lqv 600 600`: the baseline, on the generated query, with all values.
answer : String → String
answer text = parse (primStringToList text)
  where
  with-budgets : Maybe Engine → Maybe Source → Maybe Demand → Maybe (Nat × Nat) → String
  with-budgets (just e) (just s) (just d) (just (n , f)) = perform e s d n f
  with-budgets _ _ _ _ = "not a request\n"
  parse : List Char → String
  parse (e ∷ s ∷ d ∷ ' ' ∷ cs) = with-budgets (engine e) (source s) (demand d) (budgets cs)
  parse _ = "not a request\n"
