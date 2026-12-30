{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35J, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. A keeper is made for a ticket without a unit.
--   r, f  CA34J.Program's commands for one keeper, and for one keeper that is used twice. Each answer is printed, with "again" if it is the kept one
-- For these there are CA33J's pattern of units, how many demands there are, and the code. The step is CA34J.Program's `evaluated`.
--   E    CA34J's owner, each demand with the handle of the answer before it
--   K    the same with a keeper
--   R    the same, but the first answer to every command gets lost, and it is delivered once more
--   A    as K, and a list of all answers so far is kept too
-- For M there are how many desks, which command each of them accepts last (0 the opening, 1 a demand, 2 a pause, 3 a closing), 1 to keep its
-- answer or 0 to forget it, and the code. All desks are held at once. Each has its own copy of the code in its opening. It prints a sum over all desks.
module CA35J.Program where

open import Kics.Base
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)
open import Asking using (_&_)
open import CA12D.Program using (lines)
open import CA14C.Project using (size)
open import CA23F.Program using (numbers ; one ; _>>=_)
open import CA29J.Ask
open import CA30J.Program using (means)
open import CA30J.Tied
open import CA31J.Batch hiding (module Batches)
open import CA32J.Program using (Sums ; User ; adding)
open import CA33J.Program using (Pattern ; sixteenth ; pattern-of)
open import CA34J.Owner
open import CA34J.Program using (Tally ; tally ; add ; sums-shown ; evaluated ; once-each ; said ; end-shown ; listed)
open import CA35J.Recovery

open Desk means
open Owners means
open Keepers means

------------------------------------------------------------------------
-- 1. Commands

response : Response → String
response (new s)      = said (done s)
response (again s)    = "again " & said (done s)
response (declined w) = said (refused w)

shown-all : List Response × Keeper → String
shown-all (rs , K) = each rs & "| " & primShowNat (turn (holder K)) & " " & end-shown (holds (holder K))
  where
  each : List Response → String
  each []       = ""
  each (r ∷ rs) = response r & " ; " & each rs

------------------------------------------------------------------------
-- 2. Many demands

-- Of each command so many answers get lost. This looks at the command's number, which would be left as a sum of ones otherwise.
always : Nat → Nat → Nat
always n zero    = n
always n (suc _) = n

keeper-shown : Tally × Keeper → String
keeper-shown (x , K) = sums-shown (x , holder K)

Everything : Set
Everything = Tally × List Answer

-- Every answer is worked out and kept.
add-all : {Y : Set} → Everything → Answer → (Everything → Y) → Y
add-all (x , rs) r k = add x r λ x → k (x , r ∷ rs)

everything-shown : Everything × Keeper → String
everything-shown ((x , rs) , K) = primShowNat (size rs) & " answers kept | " & keeper-shown (x , K)

------------------------------------------------------------------------
-- 3. Many desks

copied : Code → Code
copied []       = []
copied (n ∷ ns) = primForce (copied ns) λ ns → n ∷ ns

all-of : {X : Set} → (X → Nat) → List X → Nat
all-of f []       = 0
all-of f (x ∷ xs) = primForce (f x) λ n → primForce (all-of f xs) λ m → n + m

weight : Response → Nat
weight (new (open-now h))   = serial h
weight (new (paused h))     = serial h
weight (new closed)         = 1
weight (new (answered r h)) = primForce (User.use adding (User.none adding) r) λ _ → serial h
weight (again _)            = 1000
weight (declined _)         = 1000000

forgetful : Bool → Keeper → Keeper
forgetful true  K = K
forgetful false K = keeper (holder K) nothing

-- What the desk accepts, with every answer worked out
one-desk : Code → Ticket → List Act → Bool → Nat → Keeper × Nat
one-desk c T acts keep d = go 0 (open-for (copied c) ∷ acts) (starting d T) 0
  where
  go : Nat → List Act → Keeper → Nat → Keeper × Nat
  go t []       K n = forgetful keep K , n
  go t (a ∷ as) K n = by (recover evaluated (command (handle d t) a) K)
    where
    by : Response × Keeper → Keeper × Nat
    by (r , K) = primForce (weight r) λ m → primForce (n + m) λ n → go (suc t) as K n

desks : Nat → (Nat → Keeper × Nat) → List Keeper → Nat → List Keeper × Nat
desks zero    f Ks n = Ks , n
desks (suc d) f Ks n = by (f d)
  where
  by : Keeper × Nat → List Keeper × Nat
  by (K , m) = primForce K λ K → primForce (n + m) λ n → desks d f (K ∷ Ks) n

-- The list is needed until the last of these sums, so it is all there while the first ones run.
desks-shown : List Keeper × Nat → String
desks-shown (Ks , n) = primShowNat n & " " & times 32 0
  where
  times : Nat → Nat → String
  times zero    m = primShowNat m & " " & primShowNat (all-of (λ K → kept-count (last K)) Ks) & " kept\n"
    where
    kept-count : Maybe Kept → Nat
    kept-count nothing  = 0
    kept-count (just _) = 1
  times (suc i) m = primForce (all-of (λ K → turn (holder K) + number (holder K)) Ks + m) λ m → times i m

last-act : Nat → Maybe (List Act)
last-act 0 = just []
last-act 1 = just (units 1 ∷ [])
last-act 2 = just (pause ∷ [])
last-act 3 = just (close ∷ [])
last-act _ = nothing

------------------------------------------------------------------------
-- 4. Requests

line : List Char → String
line []       = ""
line (e ∷ cs) = whole (numbers (suc (size cs)) cs >>= λ ns → request e ns)
  where
  start : Pattern → Nat
  start sixteenth = 15
  start _         = 0
  opening : Code → Client → Client
  opening c P = send (command (handle 0 0) (open-for c)) λ _ → P
  many : Char → Pattern → Nat → Code → Ticket → Maybe String
  many 'E' p n c T = just (sums-shown (talk add evaluated (opening c (once-each p (start p) n (handle 0 1))) (tally (User.none adding) 0) (fresh 0 T)))
  many 'K' p n c T = just (keeper-shown (talk-over add (always 0) evaluated 0 (opening c (once-each p (start p) n (handle 0 1))) (tally (User.none adding) 0) (starting 0 T)))
  many 'R' p n c T = just (keeper-shown (talk-over add (always 1) evaluated 0 (opening c (once-each p (start p) n (handle 0 1))) (tally (User.none adding) 0) (starting 0 T)))
  many 'A' p n c T = just (everything-shown (talk-over add-all (always 0) evaluated 0 (opening c (once-each p (start p) n (handle 0 1))) (tally (User.none adding) 0 , []) (starting 0 T)))
  many _   p n c T = nothing
  keep? : Nat → Bool
  keep? zero    = false
  keep? (suc _) = true
  request : Char → List Nat → Maybe String
  request 'r' ns = one ns >>= λ (d , ns) → listed ns >>= λ (Cs , c) → issue c 0 >>= λ T → just (shown-all (delivered short Cs (starting d T)))
  request 'f' ns = one ns >>= λ (d , ns) → listed ns >>= λ (As , ns) → listed ns >>= λ (Bs , ns) → listed ns >>= λ (Cs , c) → issue c 0 >>= λ T →
    just (both-sides Bs Cs (snd (delivered short As (starting d T))))
    where
    both-sides : List Command → List Command → Keeper → String
    both-sides Bs Cs K = shown-all (delivered short Bs K) & shown-all (delivered short Cs K)
  request 'M' ns = one ns >>= λ (n , ns) → one ns >>= λ (a , ns) → last-act a >>= λ as → one ns >>= λ (k , c) → issue c 0 >>= λ T →
    just (desks-shown (desks n (one-desk c T as (keep? k)) [] 0))
  request e   ns = one ns >>= λ (p , ns) → pattern-of p >>= λ p → one ns >>= λ (n , c) → issue c 0 >>= λ T → many e p n c T
  whole : Maybe String → String
  whole (just s) = s
  whole nothing  = "not a request\n"

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
