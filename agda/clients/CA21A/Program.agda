{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21A, a compiled client. A request of the command line is
--
--   <store><client><tree> <n> <first> <wanted> <quota> <wanted> <quota> ...
--
-- a search by rounds of that tree from the limit `first`, and any number of CA11J's
-- requests one after the other. It prints one part for each request, each followed by `;`,
-- and then whether anything is left. All clients are CA20I.Program's, but with a store:
--
--   store   l  the list    c  the compressed store
--   client  c  the answers and `#` with the transitions, both from one reply
--           r  the same, but the transitions are printed first
--           v  the answers alone, from the same reply    t  the transitions alone
--           p  the answers, from CA11J's `more-in`, which doesn't count
--           h  all requests at once by `serve-counted-in`: one part for all of them
--   and three clients that print what c prints and are wrong on purpose:
--           s  asks `more-in` for the answers, and runs the counted search again for the number
--           n  names the reply in a `let`
--           u  uses a copy of the counted request that isn't opaque: with the compressed
--              store all of it, and with the list only the step from CA20I's record to ours
--
--   tree    h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--           c  a complete tree of height n whose leaves are all the answer 1 (the same)
--           k  a complete tree of height n, and at the end of each path its first choice again
--           b  the same below a stem of n choices, with height 10 (CA17D.Workloads)
--           and those of CA10J.Program, such as u for `upTo n` and t for `triangle n`
--
-- No proof is imported.
module CA21A.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; _&_)
open import CA10F.Program using (showStatus)
open import CA10J.Program using (Work; work; works)
open import CA14G.Workloads using (hidden; flood)
open import CA17D.Workloads using (broom; close)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA20I.Counting using (Reply; reply; more-counted)
open import CA21A.Counting
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

values : (τ : Ty) → List (Val τ) → String
values τ []       = ""
values τ (v ∷ vs) = showValue τ v & " " & values τ vs

part : (τ : Ty) → List (Val τ) → Nat → String
part τ vs n = values τ vs & "#" & primShowNat n & " ; "

-- A client serves one request, and says what it prints and where it goes on.
Client : Keeping → Ty → Set
Client h τ = Request → SessionIn h (Val τ) → String × SessionIn h (Val τ)

serve-each : (h : Keeping) (τ : Ty) → Client h τ → List Request → SessionIn h (Val τ) → String
serve-each h τ client []       x = showStatus (state-in h x) & "\n"
serve-each h τ client (r ∷ rs) x = next (client r x)
  where
  next : String × SessionIn h (Val τ) → String
  next (text , y) = text & serve-each h τ client rs y

number-last number-first values-only number-only without-number : (h : Keeping) (τ : Ty) → Client h τ
number-last h τ r x with more-counted-in h r x
... | reply-in vs y n = part τ vs n , y
number-first h τ r x with more-counted-in h r x
... | reply-in vs y n = ("#" & primShowNat n & " " & values τ vs & "; ") , y
values-only h τ r x with more-counted-in h r x
... | reply-in vs y _ = (values τ vs & "; ") , y
number-only h τ r x with more-counted-in h r x
... | reply-in _ y n = ("#" & primShowNat n & " ; ") , y
without-number h τ r x with more-in h r x
... | vs , y = (values τ vs & "; ") , y

all-at-once : (h : Keeping) (τ : Ty) → List Request → SessionIn h (Val τ) → String
all-at-once h τ rs x with serve-counted-in h rs x
... | reply-in vs y n = part τ vs n & showStatus (state-in h y) & "\n"

------------------------------------------------------------------------
-- Wrong on purpose: the results are right, and the search runs more than once

second-walk : (h : Keeping) (τ : Ty) → Client h τ
second-walk h τ r x with more-in h r x | more-counted-in h r x
... | vs , y | reply-in _ _ n = part τ vs n , y

named : (h : Keeping) (τ : Ty) → Client h τ
named h τ r x = let next = more-counted-in h r x in part τ (answers-in next) (transitions-in next) , left-in next

unfolded : {A : Set} → Request → Sessionᶜ A → ReplyIn compressed A
unfolded (k answers-within quota) x = counted-fromᶜ quota (ask-countedᶜ k quota (resumedᶜ x))

unfolded-list : {A : Set} → Request → Session A → ReplyIn list A
unfolded-list r s = renamed (more-counted r s)
  where
  renamed : {A : Set} → Reply A → ReplyIn list A
  renamed (reply vs s n) = reply-in vs s n

not-opaque : (h : Keeping) (τ : Ty) → Client h τ
not-opaque list τ r x with unfolded-list r x
... | reply-in vs y n = part τ vs n , y
not-opaque compressed τ r x with unfolded r x
... | reply-in vs y n = part τ vs n , y

------------------------------------------------------------------------
-- Reading

tree : Char → Nat → Maybe Work
tree 'h' n = just (work nat (hidden n 40 []))
tree 'c' n = just (work nat (flood n []))
tree 'k' n = just (work nat (broom 0 (close n)))
tree 'b' n = just (work nat (broom n (close (n + 10))))
tree w   n = works w n

Serving : Keeping → Ty → Set
Serving h τ = List Request → SessionIn h (Val τ) → String

serving : (h : Keeping) → Char → (τ : Ty) → Maybe (Serving h τ)
serving h          'c' τ = just (serve-each h τ (number-last h τ))
serving h          'r' τ = just (serve-each h τ (number-first h τ))
serving h          'v' τ = just (serve-each h τ (values-only h τ))
serving h          't' τ = just (serve-each h τ (number-only h τ))
serving h          'p' τ = just (serve-each h τ (without-number h τ))
serving h          'h' τ = just (all-at-once h τ)
serving h          's' τ = just (serve-each h τ (second-walk h τ))
serving h          'n' τ = just (serve-each h τ (named h τ))
serving h          'u' τ = just (serve-each h τ (not-opaque h τ))
serving _          _   τ = nothing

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

  serve-all : Keeping → Char → Work → Nat → Maybe (List Request) → String
  serve-all h c (work τ t) first (just rs) with serving h c τ
  ... | just f  = f rs (by-rounds-in h first t)
  ... | nothing = "not a request\n"
  serve-all h c w first nothing = "not a request\n"

  perform : Keeping → Char → Char → Maybe (List Nat) → String
  perform h c w (just (n ∷ first ∷ ns)) with tree w n
  ... | just x  = serve-all h c x first (requests ns)
  ... | nothing = "not a request\n"
  perform _ _ _ _ = "not a request\n"

  read : List Char → String
  read ('l' ∷ c ∷ w ∷ ' ' ∷ cs) = perform list c w (numbers cs cs)
  read ('c' ∷ c ∷ w ∷ ' ' ∷ cs) = perform compressed c w (numbers cs cs)
  read _                        = "not a request\n"
