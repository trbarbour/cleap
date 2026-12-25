{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, a compiled client that chooses its engine at run time. A request is
-- `<store><join><member><demand> <n> <fuel>`, as in CA10J.Program:
--
--   store   l the list   t the trie   c the trie with compressed paths
--   join    s strict   w waiting       (`==` in place of both: `reference`)
--           a no join: the answers as a stream
--   member  those of CA10J.Program: u `upTo n`, t `triangle n`, d three choices after n calls, ...
--   demand  r the status and every answer   1 the first answer alone   s the status alone
--           c a checksum of all answers (CA13A's, which reads every number), and then the status
--
-- or `by<member><demand> <n> <first> <k> <quota> <times>`, the search by rounds from the limit
-- `first`: so many requests, each for k answers within that quota. With r there are fewer
-- requests if nothing is left; after the answers of each one comes `;`, and at the end the
-- status. With a the outcome of all requests is printed as an engine's is. Three more make
-- one request, so that its work can be counted: f prints only its answers, after a `cut`
-- that is always there; l prints only the status of what is left; w and n use both, and get
-- it wrong: w with a copy of `more` that isn't opaque, n with a `let`. There is one member
-- more here, h: one answer of price n, beside trees of height 40 that only fail
-- (CA14G.Workloads); and b: 1,024 paths of n + 10 choices whose keys begin one another, all
-- waiting at once (CA17D.Workloads). With `bc` for `by` the store is the compressed one. The
-- requests w and n have only `by`.
--
-- No proof is imported.
module CA11J.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; showOutcome; _&_)
open import CA10F.Program using (showStatus)
open import CA10J.Program using (Work; work; works)
open import CA14G.Machine using (module Keep)
open import CA14G.Workloads using (hidden)
open import CA17D.Workloads using (broom; close)
open import CA11J.Engines
open import CA11J.Rounds
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn; by-rounds-in; more-in; state-in; given-in)
open import CA11J.Streams
open import CA13A.Demands using (fold!; foldl!; mix)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

engine : Char → Char → Maybe Engine
engine '=' '=' = just reference
engine 'l' 's' = just (list with-join strict)
engine 'l' 'w' = just (list with-join waiting)
engine 't' 's' = just (trie with-join strict)
engine 't' 'w' = just (trie with-join waiting)
engine 'c' 's' = just (compressed with-join strict)
engine 'c' 'w' = just (compressed with-join waiting)
engine _   _   = nothing

show : (τ : Ty) → Char → Outcome (Val τ) → String
show τ 'r' o = showOutcome τ o
show τ 's' o = showStatus (status o) & "\n"
show τ '1' o with answers o
... | []    = "none\n"
... | v ∷ _ = showValue τ v & "\n"
show τ 'c' o = summed (foldl! (mix τ) 0 (answers o)) (status o)
  where
  summed : Nat → Status → String
  summed n p = primShowNat n & " " & showStatus p & "\n"
show τ _   o = "not a request\n"

-- The same requests with a stream. Each is served by one client of CA11J.Streams.
show-stream : (τ : Ty) → Char → Stream (Val τ) → String
show-stream τ 'r' s = all (fold (λ text v → text & " " & showValue τ v) "" s)
  where
  all : String × Status → String
  all (text , p) = showStatus p & text & "\n"
show-stream τ 's' s = showStatus (final s) & "\n"
show-stream τ '1' s = first (front (take 1 s))
  where
  first : List (Val τ) → String
  first []      = "none\n"
  first (v ∷ _) = showValue τ v & "\n"
show-stream τ 'c' s = summed (fold! (mix τ) 0 s)
  where
  summed : Nat × Status → String
  summed (n , p) = primShowNat n & " " & showStatus p & "\n"
show-stream τ _   s = "not a request\n"

perform : Engine ⊎ Store → Work → Char → Nat → String
perform (inl e) (work τ t) d fuel = show τ d (search-by e fuel t)
perform (inr s) (work τ t) d fuel = show-stream τ d (stream-by s fuel t)

searcher : Char → Char → Maybe (Engine ⊎ Store)
searcher 'l' 'a' = just (inr list)
searcher 't' 'a' = just (inr trie)
searcher 'c' 'a' = just (inr compressed)
searcher s   j   with engine s j
... | just e  = just (inl e)
... | nothing = nothing

batches : (h : Keeping) (τ : Ty) (k quota times : Nat) → SessionIn h (Val τ) → String
batches h τ k quota zero    s = showStatus (state-in h s) & "\n"
batches h τ k quota (suc m) s with state-in h s | more-in h (k answers-within quota) s
... | exhausted | _      = "exhausted\n"
... | cut       | vs , r = all vs & "; " & batches h τ k quota m r
  where
  all : List (Val τ) → String
  all []       = ""
  all (v ∷ vs) = showValue τ v & " " & all vs

-- One request by clients that use one part of what it gives. Each must cost one search.
answers-only : (h : Keeping) (τ : Ty) → Request → SessionIn h (Val τ) → String
answers-only h τ r s with more-in h r s
... | vs , _ = showOutcome τ (outcome vs cut)

left-only : (h : Keeping) (τ : Ty) → Request → SessionIn h (Val τ) → String
left-only h τ r s with more-in h r s
... | _ , rest = showStatus (state-in h rest) & "\n"

-- The mistake that `opaque` rules out, on purpose: it computes the same, but Agda copies it
-- to each place that uses a part of the result. It shows that the count notices this.
unfolded-more : {A : Set} → Request → Session A → List A × Session A
unfolded-more (k answers-within quota) s = paused (Keep.ask by-one k quota (resumed s))

repeated : (τ : Ty) → Request → Session (Val τ) → String
repeated τ r s with unfolded-more r s
... | vs , rest = showOutcome τ (outcome vs (state-of rest))

-- The mistake that `opaque` doesn't rule out. Agda replaces a `let` by what it stands for, so
-- the request is there twice. GHC may merge the two, or may not.
named : (τ : Ty) → Request → Session (Val τ) → String
named τ r s = let next = more r s in showOutcome τ (outcome (fst next) (state-of (snd next)))

member-by-rounds : Char → Nat → Maybe Work
member-by-rounds 'h' n = just (work nat (hidden n 40 []))
member-by-rounds 'b' n = just (work nat (broom n (close (n + 10))))
member-by-rounds w   n = works w n

program : String → String
program input = read (primStringToList input)
  where
  with-numbers : Maybe (Engine ⊎ Store) → Char → Char → Maybe (Nat × List Char) → String
  with-numbers (just e) w d (just (n , ' ' ∷ cs)) with works w n | last cs
  ... | just x | just fuel = perform e x d fuel
  ... | _      | _         = "not a request\n"
  with-numbers _ _ _ _ = "not a request\n"

  numbers : Nat → List Char → Maybe (List Nat)
  numbers zero    cs = nothing
  numbers (suc zero) cs with last cs
  ... | just n  = just (n ∷ [])
  ... | nothing = nothing
  numbers (suc m) cs with number cs
  ... | just (n , ' ' ∷ ds) = after (numbers m ds)
    where
    after : Maybe (List Nat) → Maybe (List Nat)
    after (just ns) = just (n ∷ ns)
    after nothing   = nothing
  ... | _ = nothing

  wrong : Keeping → String → String
  wrong list       text = text
  wrong compressed _    = "not a request\n"

  in-rounds : Keeping → Char → Char → Maybe (List Nat) → String
  in-rounds h w d (just (n ∷ first ∷ k ∷ quota ∷ times ∷ [])) with member-by-rounds w n | d
  ... | just (work τ t) | 'r' = batches h τ k quota times (by-rounds-in h first t)
  ... | just (work τ t) | 'a' = showOutcome τ (given-in h (copies times) (by-rounds-in h first t))
    where
    copies : Nat → List Request
    copies zero    = []
    copies (suc m) = k answers-within quota ∷ copies m
  ... | just (work τ t) | 'f' = answers-only h τ (k answers-within quota) (by-rounds-in h first t)
  ... | just (work τ t) | 'l' = left-only h τ (k answers-within quota) (by-rounds-in h first t)
  ... | just (work τ t) | 'w' = wrong h (repeated τ (k answers-within quota) (by-rounds first t))
  ... | just (work τ t) | 'n' = wrong h (named τ (k answers-within quota) (by-rounds first t))
  ... | _               | _   = "not a request\n"
  in-rounds _ _ _ _ = "not a request\n"

  read : List Char → String
  read ('b' ∷ 'c' ∷ w ∷ d ∷ ' ' ∷ cs) = in-rounds compressed w d (numbers 5 cs)
  read ('b' ∷ 'y' ∷ w ∷ d ∷ ' ' ∷ cs) = in-rounds list w d (numbers 5 cs)
  read (s ∷ j ∷ w ∷ d ∷ ' ' ∷ cs) = with-numbers (searcher s j) w d (number cs)
  read _                          = "not a request\n"
