{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21B, compiled clients that read page after page. A request of the command line is
--
--   <client><tree> <n> <first> <period> <wanted> <quota> <wanted> <quota> ...
--
-- a search by rounds of that tree from the limit `first`, one page for each pair of
-- numbers. The text of a page has its answers, `@` with the transitions so far, and `;`.
--
--   client  p  puts its search away after each page whose number is a multiple of the
--              period, and builds the tree anew to go on. With 0 it never does
--           r  the same, but it holds the root of one tree and searches that again
--           k  keeps the number of answers too, asks again for all of them from the start, and
--              leaves out those that it had. It puts its search away after every page
--           q  as p with 1, but it saves the sum of its quotas. Wrong on purpose
--           o  one page: the period is the number that was saved. This client has nothing else
--
--   tree    h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--           c  a complete tree of height n whose leaves are all the answer 1 (the same)
--           k  a complete tree of height n, and at the end of each path its first choice again (CA17D.Workloads)
--           u  `upTo n`, built by the generator (CA10F.Workload)
--
-- No proof is imported.
module CA21B.Program where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; _&_)
import CA10F.Workload as W
open import CA14G.Workloads using (hidden; flood)
open import CA17D.Workloads using (broom; close)
open import CA11F.Machine using (length)
open import CA11J.Rounds
open import CA20I.Counting using (Reply; reply; more-counted)
open import CA21B.Paging
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

module Clients {S : Set} (τ : Ty) (build : S → Tree (Val τ)) (first : Nat) where

  values : List (Val τ) → String
  values []       = ""
  values (v ∷ vs) = showValue τ v & " " & values vs

  shown : Page (Val τ) → String
  shown (vs , T) = values vs & "@" & primShowNat T & " ; "

  all-shown : List (Page (Val τ)) → List String
  all-shown []       = []
  all-shown (p ∷ ps) = shown p ∷ all-shown ps

  -- When to save: `m` pages are still to be held.
  every : (period m : Nat) → List Request → List (Request × After)
  every zero       m       []       = []
  every zero       m       (r ∷ rs) = (r , hold) ∷ every zero m rs
  every (suc p)    m       []       = []
  every (suc p)    zero    (r ∷ rs) = (r , save) ∷ every (suc p) p rs
  every (suc p)    (suc m) (r ∷ rs) = (r , hold) ∷ every (suc p) m rs

  less-one : Nat → Nat
  less-one zero    = zero
  less-one (suc n) = n

  paging : S → (period : Nat) → List Request → List String
  paging s period rs = all-shown (from-start build first s (every period (less-one period) rs))

  -- With `m` answers read within T transitions, m + k within T + q begins anew.
  drop : Nat → List (Val τ) → List (Val τ)
  drop zero    vs       = vs
  drop (suc m) []       = []
  drop (suc m) (_ ∷ vs) = drop m vs

  leaving-out : S → (m T : Nat) → List Request → List String
  leaving-out s m T []                          = []
  leaving-out s m T ((k answers-within q) ∷ rs) = go (more-counted ((m + k) answers-within (T + q)) (fresh build first s))
    where
    new : List (Val τ) → Nat → List String
    new vs n = shown (vs , n) ∷ leaving-out s (m + length vs) n rs
    go : Reply (Val τ) → List String
    go (reply vs _ n) = new (drop m vs) n

  by-quotas : S → Nat → List Request → List String
  by-quotas s T []                          = []
  by-quotas s T ((k answers-within q) ∷ rs) = go (more-counted (k answers-within q) (go-back build first s T))
    where
    go : Reply (Val τ) → List String
    go (reply vs _ _) = shown (vs , T + q) ∷ by-quotas s (T + q) rs

  alone : S → Nat → List Request → List String
  alone s T (r ∷ []) = text (one-page build first s T r)
    where
    text : Maybe (Page (Val τ)) → List String
    text nothing  = "no such place" ∷ []
    text (just p) = shown p ∷ []
  alone s T _        = "not a request" ∷ []

------------------------------------------------------------------------
-- Reading

record Family : Set where
  constructor family
  field
    ty    : Ty
    grown : Nat → Tree (Val ty)

families : Char → Maybe Family
families 'h' = just (family nat (λ n → hidden n 40 []))
families 'c' = just (family nat (λ n → flood n []))
families 'k' = just (family nat (λ n → broom 0 (close n)))
families 'u' = just (family _ (W.tree W.chain))
families _   = nothing

perform : Char → Family → (n first period : Nat) → List Request → List String
perform 'p' (family τ grown) n first period rs = Clients.paging τ grown first n period rs
perform 'r' (family τ grown) n first period rs = Clients.paging τ (λ t → t) first (grown n) period rs
perform 'k' (family τ grown) n first period rs = Clients.leaving-out τ grown first n 0 0 rs
perform 'q' (family τ grown) n first period rs = Clients.by-quotas τ grown first n 0 rs
perform 'o' (family τ grown) n first period rs = Clients.alone τ grown first n period rs
perform _   _                n first period rs = "not a request" ∷ []

serve-line : String → List String
serve-line input = read (primStringToList input)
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

  go : Char → Maybe Family → Maybe (List Nat) → List String
  go c (just f) (just (n ∷ first ∷ period ∷ ns)) with requests ns
  ... | just rs = perform c f n first period rs
  ... | nothing = "not a request" ∷ []
  go _ _ _ = "not a request" ∷ []

  read : List Char → List String
  read (c ∷ w ∷ ' ' ∷ cs) = go c (families w) (numbers cs cs)
  read _                  = "not a request" ∷ []
