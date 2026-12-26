{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20I, a compiled client. A request of the command line is
--
--   <client><tree> <n> <first> <wanted> <quota> <wanted> <quota> ...
--
-- a search by rounds of that tree from the limit `first`, and any number of CA11J's
-- requests one after the other. It prints one part for each request, each followed by `;`,
-- and then whether anything is left.
--
--   client  c  the answers and `#` with the transitions, both from one reply
--           r  the same, but the transitions are printed first
--           v  the answers alone, from the same reply    t  the transitions alone
--           p  the answers, from CA11J's `more`, which doesn't count
--           h  all requests at once by `serve-counted`: one part for all of them
--           a  the same as c, but the search adds one to a counter for each transition
--   and three clients that print what c prints and are wrong on purpose:
--           s  asks `more` for the answers, and runs the counted search again for the number
--           u  uses a copy of `more-counted` that isn't opaque
--           n  names the reply in a `let`
--
--   tree    h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--           c  a complete tree of height n whose leaves are all the answer 1 (the same)
--           and those of CA10J.Program, such as u for `upTo n` and t for `triangle n`
--
-- No proof is imported.
module CA20I.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; _&_)
open import CA10F.Program using (showStatus)
open import CA10J.Program using (Work; work; works)
open import CA14G.Machine using (item; onto; module Keep)
open import CA14G.Workloads using (hidden; flood)
open import CA11J.Rounds
open import CA20I.Counting
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

values : (τ : Ty) → List (Val τ) → String
values τ []       = ""
values τ (v ∷ vs) = showValue τ v & " " & values τ vs

part : (τ : Ty) → List (Val τ) → Nat → String
part τ vs n = values τ vs & "#" & primShowNat n & " ; "

-- A client serves one request, and says what it prints and where it goes on.
Client : Ty → Set
Client τ = Request → Session (Val τ) → String × Session (Val τ)

serve-each : (τ : Ty) → Client τ → List Request → Session (Val τ) → String
serve-each τ client []       s = showStatus (state-of s) & "\n"
serve-each τ client (r ∷ rs) s = next (client r s)
  where
  next : String × Session (Val τ) → String
  next (text , s) = text & serve-each τ client rs s

number-last number-first values-only number-only without-number : (τ : Ty) → Client τ
number-last τ r s with more-counted r s
... | reply vs s′ n = part τ vs n , s′
number-first τ r s with more-counted r s
... | reply vs s′ n = ("#" & primShowNat n & " " & values τ vs & "; ") , s′
values-only τ r s with more-counted r s
... | reply vs s′ _ = (values τ vs & "; ") , s′
number-only τ r s with more-counted r s
... | reply _ s′ n = ("#" & primShowNat n & " ; ") , s′
without-number τ r s with more r s
... | vs , s′ = (values τ vs & "; ") , s′

all-at-once : (τ : Ty) → List Request → Session (Val τ) → String
all-at-once τ rs s with serve-counted rs s
... | reply vs s′ n = part τ vs n & showStatus (state-of s′) & "\n"

------------------------------------------------------------------------
-- The other way to count: a number that grows with each transition

open Keep using (Search; search′; state; still; advance; opened)

ask-adding : {A : Set} → (n k q : Nat) → Search A → Nat × Search A
ask-adding n zero    q       s                                        = n , s
ask-adding n (suc k) zero    s                                        = n , s
ask-adding n (suc k) (suc q) s@(search′ g (state vs [] []))           = n , s
ask-adding n (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))     = ask-adding (suc n) (suc k) q (search′ (by-one g) (state vs (opened g ws []) []))
ask-adding n (suc k) (suc q) (search′ g (state vs (item m δ t ∷ p) ws)) = ask-adding (suc n) (still t k) q (search′ g (advance vs ws m δ t p))

opaque
  more-adding : {A : Set} → Request → Session A → Reply A
  more-adding (k answers-within quota) s = as-reply (ask-adding zero k quota (resumed s))
    where
    as-reply : {A : Set} → Nat × Search A → Reply A
    as-reply (n , search′ _ (state vs ps ws)) = reply (onto vs []) (session ps ws) n

adding : (τ : Ty) → Client τ
adding τ r s with more-adding r s
... | reply vs s′ n = part τ vs n , s′

------------------------------------------------------------------------
-- Wrong on purpose: the results are right, and the search runs more than once

second-walk : (τ : Ty) → Client τ
second-walk τ r s with more r s | more-counted r s
... | vs , s′ | reply _ _ n = part τ vs n , s′

unfolded : {A : Set} → Request → Session A → Reply A
unfolded (k answers-within quota) s = counted-from quota (ask-counted k quota (resumed s))

not-opaque : (τ : Ty) → Client τ
not-opaque τ r s with unfolded r s
... | reply vs s′ n = part τ vs n , s′

named : (τ : Ty) → Client τ
named τ r s = let next = more-counted r s in part τ (answers-given next) (transitions next) , left-over next

------------------------------------------------------------------------
-- Reading

tree : Char → Nat → Maybe Work
tree 'h' n = just (work nat (hidden n 40 []))
tree 'c' n = just (work nat (flood n []))
tree w   n = works w n

serving : Char → (τ : Ty) → Maybe (List Request → Session (Val τ) → String)
serving 'c' τ = just (serve-each τ (number-last τ))
serving 'r' τ = just (serve-each τ (number-first τ))
serving 'v' τ = just (serve-each τ (values-only τ))
serving 't' τ = just (serve-each τ (number-only τ))
serving 'p' τ = just (serve-each τ (without-number τ))
serving 'h' τ = just (all-at-once τ)
serving 'a' τ = just (serve-each τ (adding τ))
serving 's' τ = just (serve-each τ (second-walk τ))
serving 'u' τ = just (serve-each τ (not-opaque τ))
serving 'n' τ = just (serve-each τ (named τ))
serving _   τ = nothing

program : String → String
program input = read (primStringToList input)
  where
  -- At most as many numbers as there are characters.
  numbers : List Char → List Char → Maybe (List Nat)
  numbers []         cs = nothing
  numbers (_ ∷ more) cs with number cs
  ... | just (n , ' ' ∷ ds) = with-first (numbers more ds)
    where
    with-first : Maybe (List Nat) → Maybe (List Nat)
    with-first (just ns) = just (n ∷ ns)
    with-first nothing   = nothing
  ... | _ = the-last (last cs)
    where
    the-last : Maybe Nat → Maybe (List Nat)
    the-last (just n) = just (n ∷ [])
    the-last nothing  = nothing

  requests : List Nat → Maybe (List Request)
  requests []           = just []
  requests (_ ∷ [])     = nothing
  requests (k ∷ q ∷ ns) with requests ns
  ... | just rs = just (k answers-within q ∷ rs)
  ... | nothing = nothing

  serve-all : Char → Work → Nat → Maybe (List Request) → String
  serve-all c (work τ t) first (just rs) with serving c τ
  ... | just f  = f rs (by-rounds first t)
  ... | nothing = "not a request\n"
  serve-all c w first nothing = "not a request\n"

  perform : Char → Char → Maybe (List Nat) → String
  perform c w (just (n ∷ first ∷ ns)) with tree w n
  ... | just x  = serve-all c x first (requests ns)
  ... | nothing = "not a request\n"
  perform _ _ _ = "not a request\n"

  read : List Char → String
  read (c ∷ w ∷ ' ' ∷ cs) = perform c w (numbers cs cs)
  read _                  = "not a request\n"
