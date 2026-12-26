{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, a compiled client of the counted requests. A line of its input is
--
--   <way><store><store><tree> <n> <first> <k> <quota> <times>
--
-- so many requests, each for k answers within that quota, to the search by rounds of that
-- tree from the limit `first`. After each request it prints the answers, `;`, the
-- transitions and the status.
--
--   way     h  holds its session
--           s  keeps the sum of the transitions alone, and resumes from it for each request,
--              on the two stores in turn
--           m  holds, and asks CA11J.RoundsStores.more-in. It prints 0 for the transitions
--   store   l  the list      c  the compressed one
--   tree    h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--           c  a complete tree of height n whose leaves are all the answer 1 (the same)
--
-- No proof is imported.
module CA11J.RoundsCountedProgram where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Asking using (number; last; _&_)
open import CA10F.Program using (showStatus)
open import CA14G.Workloads using (hidden; flood)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn; by-rounds-in; more-in; state-in)
open import CA11J.RoundsCounted
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

values : List Nat → String
values []       = ""
values (v ∷ vs) = primShowNat v & " " & values vs

told : {h : Keeping} → List Nat → Nat → SessionIn h Nat → String
told {h} vs n x = values vs & "; " & primShowNat n & " " & showStatus (state-in h x) & "\n"

module _ (build : Nat → Tree Nat) (n first : Nat) (r : Request) where

  holding : {h : Keeping} → Nat → SessionIn h Nat → String
  held-on : {h : Keeping} → Nat → ReplyIn h Nat → String
  holding     zero    x = ""
  holding {h} (suc m) x = held-on m (more-counted-in h r x)
  held-on m (reply-in vs x k) = told vs k x & holding m x

  -- T is the sum, h the next store and h′ the one after it.
  saving   : (h h′ : Keeping) → Nat → (T : Nat) → String
  saved-on : {h : Keeping} (h′ : Keeping) → Nat → (T : Nat) → ReplyIn h Nat → String
  saving h h′ zero    T = ""
  saving h h′ (suc m) T = saved-on h′ m T (more-counted-in h r (resume-at h first (build n) T))
  saved-on {h} h′ m T (reply-in vs x k) = told vs k x & saving h′ h m (T + k)

  uncounted    : {h : Keeping} → Nat → SessionIn h Nat → String
  uncounted-on : {h : Keeping} → Nat → List Nat × SessionIn h Nat → String
  uncounted     zero    x = ""
  uncounted {h} (suc m) x = uncounted-on {h} m (more-in h r x)
  uncounted-on m (vs , x) = told vs 0 x & uncounted m x

store : Char → Maybe Keeping
store 'l' = just list
store 'c' = just compressed
store _   = nothing

tree : Char → Maybe (Nat → Tree Nat)
tree 'h' = just (λ n → hidden n 40 [])
tree 'c' = just (λ n → flood n [])
tree _   = nothing

way : Char → Maybe (Keeping → Keeping → (Nat → Tree Nat) → (n first : Nat) → Request → Nat → String)
way 'h' = just λ h h′ t n first r m → holding t n first r m (by-rounds-in h first (t n))
way 's' = just λ h h′ t n first r m → saving t n first r h h′ m 0
way 'm' = just λ h h′ t n first r m → uncounted t n first r m (by-rounds-in h first (t n))
way _   = nothing

none : String
none = "not a request\n"

program : String → String
program input = begin-with (primStringToList input)
  where
  numbers : Nat → List Char → Maybe (List Nat)
  numbers zero       cs = nothing
  numbers (suc zero) cs with last cs
  ... | just n  = just (n ∷ [])
  ... | nothing = nothing
  numbers (suc m) cs with number cs
  ... | just (n , ' ' ∷ ds) = with-first (numbers m ds)
    where
    with-first : Maybe (List Nat) → Maybe (List Nat)
    with-first (just ns) = just (n ∷ ns)
    with-first nothing   = nothing
  ... | _ = nothing

  begin-with : List Char → String
  begin-with (w ∷ s ∷ s′ ∷ t ∷ ' ' ∷ cs) with way w | store s | store s′ | tree t | numbers 5 cs
  ... | just f | just h | just h′ | just build | just (n ∷ first ∷ k ∷ q ∷ m ∷ []) = f h h′ build n first (k answers-within q) m
  ... | _      | _      | _       | _          | _                                 = none
  begin-with _ = none
