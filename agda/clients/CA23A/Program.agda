{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23A, compiled clients that read page after page. A line of the input is
--
--   <way><tree> <n> <first> <store><store> <word> <word> ...
--
-- a search by rounds of that tree from the limit `first`, on the first store. A session that
-- was discarded is built anew on the second one. Each page is a line: its answers, its
-- number, its status, and the transitions made again for it.
--
--   word    p<k>,<q>  a page: k answers within q transitions
--           l, c      after a page: discard, and go on with the list or the compressed store.
--                     Only `d` looks at it
--   way     d  discards where the words say so
--           n  never    a  always    g  geometric, at numbers that at least double
--           q  always, and saves the sum of its quotas. Wrong on purpose
--           r  always, and counts the transitions made again as new. Wrong on purpose
--   tree    h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--           c  a complete tree of height n whose leaves are all the answer 1 (the same)
--           k  a complete tree of height n, whose answers are computed and all differ (CA17D.Workloads)
--
-- No proof is imported.
module CA23A.Program where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Asking using (number; _&_)
open import CA10F.Program using (showStatus)
open import CA14G.Workloads using (hidden; flood)
open import CA17D.Workloads using (broom; close)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA23A.Compared using (counting; adds-quota; adds-replay)
open import CA23A.Paging
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

values : List Nat → String
values []       = ""
values (v ∷ vs) = primShowNat v & " " & values vs

lines : List (Page Nat) → List String
lines []                    = []
lines (page vs T st m ∷ ps) = (values vs & "| " & primShowNat T & " " & showStatus st & " | " & primShowNat m & "\n") ∷ lines ps

------------------------------------------------------------------------
-- Reading

tree : Char → Maybe (Nat → Tree Nat)
tree 'h' = just (λ n → hidden n 40 [])
tree 'c' = just (λ n → flood n [])
tree 'k' = just (λ n → broom 0 (close n))
tree _   = nothing

Way : Set
Way = (Nat → Tree Nat) → (first n : Nat) → (h h′ : Keeping) → List After → List Request → List (Page Nat)

way : Char → Maybe Way
way 'd' = just λ build first n h h′ as → from-start build first n by-list h as
way 'n' = just λ build first n h h′ as → from-start build first n never h tt
way 'a' = just λ build first n h h′ as → from-start build first n (always h′) h tt
way 'g' = just λ build first n h h′ as → from-start build first n (geometric h′) h 0
way 'q' = just λ build first n h h′ as → counting adds-quota build first n h′ 0
way 'r' = just λ build first n h h′ as → counting adds-replay build first n h′ 0
way _   = nothing

store : Char → Maybe Keeping
store 'l' = just list
store 'c' = just compressed
store _   = nothing

-- The words of a line.
words : List Char → List (List Char)
words cs = go cs []
  where
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  go : List Char → List Char → List (List Char)
  go []         w = back w [] ∷ []
  go ('\n' ∷ _) w = back w [] ∷ []
  go (' ' ∷ cs) w = back w [] ∷ go cs []
  go (c ∷ cs)   w = go cs (c ∷ w)

only : Maybe (Nat × List Char) → Maybe Nat
only (just (n , [])) = just n
only _               = nothing

request : List Char → Maybe Request
request ('p' ∷ cs) with number cs
... | just (k , ',' ∷ ds) with only (number ds)
...   | just q  = just (k answers-within q)
...   | nothing = nothing
request ('p' ∷ cs) | _ = nothing
request _ = nothing

Schedule : Set
Schedule = List After × List Request

schedule : List (List Char) → Maybe Schedule
kept-or  : Maybe Request → List (List Char) → Maybe Schedule
joined   : Request → After → Maybe Schedule → Maybe Schedule
schedule []       = just ([] , [])
schedule (w ∷ ws) = kept-or (request w) ws
kept-or nothing  ws                = nothing
kept-or (just r) ((c ∷ []) ∷ ws) with store c
... | just h  = joined r (discard h) (schedule ws)
... | nothing = nothing
kept-or (just r) ws                = joined r keep (schedule ws)
joined r a nothing            = nothing
joined r a (just (as , rs)) = just ((a ∷ as) , (r ∷ rs))

none : List String
none = "not a request\n" ∷ []

serve-line : String → List String
serve-line input = begin-with (words (primStringToList input))
  where
  begin-with : List (List Char) → List String
  begin-with ((w ∷ t ∷ []) ∷ n ∷ first ∷ (h ∷ h′ ∷ []) ∷ ws) with way w | tree t | only (number n) | only (number first) | store h | store h′ | schedule ws
  ... | just f | just build | just n | just m | just h | just h′ | just (as , rs) = lines (f build m n h h′ as rs)
  ... | _      | _          | _      | _      | _      | _       | _              = none
  begin-with _ = none
