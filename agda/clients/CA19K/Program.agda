{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K, EXECUTABLE SUPPORT: a session, as a function from one line to one text for
-- each request. A text is made only when it is read, and reading it needs its whole reply.
-- So a driver can time each request by itself. A line is `<engine><member><demand>` and
-- then numbers: `p m h n`, and any number of groups `k q r`, which is r requests for k
-- answers within q steps.
--
--   engine  l CA17B's search with lists, in microsteps   c CA18F's with compressed stores
--           s CA18F's with the repair of `CA19K.Once`
--           o CA17D's, which opens all that waits in one step
--           t the control: `c`, asked twice for each reply
--   member  a, b, d CA17D's `broom m` with p keys: each begins the next, they soon part, or
--           they part after h bits
--   demand  r all answers and the phase   v how many, their sum, and the phase
--   n       the first limit; each later one is higher by one
module CA19K.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number; _&_)
open import CA11C.Compressed using (leaf)
open import CA17B.Machine using (Phase; running; preparing; over)
import CA17B.Asked as BA
import CA17D.Machine as C
open import CA17D.Workloads
open import CA18F.Machine using (opening-search)
open import CA18F.Replies
open import CA18F.Same using (tries; lists)
open import CA19K.Client
open import CA19K.Once using (repaired)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

unit : Nat → Nat
unit g = g

at-once : (A : Set) → Service A
at-once A = record { S = C.Search A ; asked = C.ask unit ; held = λ s → C.latest (C.now′ s) ; seen = λ s → phase (C.now′ s)
                   ; taken = λ { (C.search′ g (C.state _ k ws)) → C.search′ g (C.state [] k ws) } }
  where
  phase : C.State A → Phase
  phase (C.state _ []      ws) = over (C.finished ws)
  phase (C.state _ (_ ∷ _) _)  = running

showPhase : Phase → String
showPhase running          = "running"
showPhase preparing        = "preparing"
showPhase (over exhausted) = "exhausted"
showPhase (over cut)       = "cut"

showSummary : Summary → String
showSummary (summary n s p) = primShowNat n & " " & primShowNat s & " " & showPhase p & "\n"

showReply : Reply Nat → String
showReply (reply vs p) = all vs
  where
  all : List Nat → String
  all []       = showPhase p & "\n"
  all (v ∷ vs) = primShowNat v & " " & all vs

works : Char → Maybe (Nat → Nat → Nat → Tree Nat)
works 'a' = just (λ p m h → broom m (close p))
works 'b' = just (λ p m h → broom m (wide p))
works 'd' = just (λ p m h → broom m (deep h p))
works _   = nothing

shows : Char → Maybe (Reply Nat → String)
shows 'r' = just showReply
shows 'v' = just (λ r → showSummary (summarise r))
shows _   = nothing

session : Char → (Reply Nat → String) → Nat → Tree Nat → List (Nat × Nat) → Maybe (List String)
session 'l' see n x qs = just (Summed.once see (lists unit Nat) qs (BA.opening-search n 0 [] x))
session 'c' see n x qs = just (Summed.once see (tries unit Nat) qs (opening-search n 0 x))
session 's' see n x qs = just (Summed.once see (repaired unit Nat) qs (opening-search n 0 x))
session 'o' see n x qs = just (Summed.once see (at-once Nat) qs (C.search′ 0 (C.start n leaf x)))
session 't' see n x qs = just (Summed.twice see (tries unit Nat) qs (opening-search n 0 x))
session _   see n x qs = nothing

times : Nat → Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
times zero    kq qs = qs
times (suc r) kq qs = kq ∷ times r kq qs

groups : List Nat → Maybe (List (Nat × Nat))
groups []               = just []
groups (k ∷ q ∷ r ∷ ns) with groups ns
... | just qs = just (times r (k , q) qs)
... | nothing = nothing
groups _                = nothing

-- Numbers, each after one space. The bound is the length of the line.
numbers : List Char → List Char → Maybe (List Nat)
numbers _        []         = just []
numbers (_ ∷ bs) (' ' ∷ cs) with number cs
... | nothing         = nothing
... | just (n , rest) with numbers bs rest
...   | just ns = just (n ∷ ns)
...   | nothing = nothing
numbers _        _          = nothing

serve : String → List String
serve line = read (primStringToList line)
  where
  refused : Maybe (List String) → List String
  refused (just ts) = ts
  refused nothing   = "not a request\n" ∷ []

  go : Char → Char → Char → Maybe (List Nat) → Maybe (List String)
  go e w d (just (p ∷ m ∷ h ∷ n ∷ ns)) with works w | shows d | groups ns
  ... | just t | just see | just qs = session e see n (t p m h) qs
  ... | _      | _        | _       = nothing
  go _ _ _ _ = nothing

  read : List Char → List String
  read (e ∷ w ∷ d ∷ cs) = refused (go e w d (numbers cs cs))
  read _                = "not a request\n" ∷ []
