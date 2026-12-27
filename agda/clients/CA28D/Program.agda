{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers. A small
-- letter takes the single pass, and the capital CA26G's passes. The letter says what is asked for:
--   c    of each increase the new ends, one for each path
--   k    only what is kept after the last increase
--   a    of each increase the new ends and what is kept
--   s    of each increase how many new ends there are, and how many paths are kept
--   u    of each increase the rows with a result
--   b    of each increase the rows with a result, and the rows with a longer route
-- and, by the single pass only,
--   p    the old table with the changes of all increases put in
--   e    of each increase all paths in their order, from the single list
--   x    wrong on purpose: `c`, where the old list is kept if nothing is new
--   y    wrong on purpose: `e`, where the kept paths come after the finished ones
-- The numbers are the fuel before, how many increases there are, the increases, how many keys are
-- requested, the keys, how many are decided, each with its key and 0 or 1, and the tree in prefix
-- form: 0 and a number for an answer, 1 for a failure, and 2, a key and the two sides for a draw.
module CA28D.Program where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map ; select)
open import CA20C.Ends using (End ; endsC ; Kind)
open import CA21G.Position using (Place)
open import CA24L.Slice using (table)
open import CA26G.Program using (_&_ ; numbers ; bit ; end-shown ; each-shown) renaming (key to key-at)
open import CA26G.Update using (Stop ; route ; given ; left ; right ; stops ; stopsC ; further ; new-ends ; behind ; below ; settled ; out-of-fuel)
open import CA28D.Controls using (keeps-old ; one-after-other)
open import CA28D.Exact using (end-of ; put-in)
open import CA28D.Fused
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primShowNat ; primStringToList)

private variable
  A : Set

record Request : Set where
  constructor request
  field
    fuel    : Nat
    amounts : List Nat
    width   : Nat
    keys    : Keys width
    before  : Decisions
    plan    : Tree Nat

private
  taken : Nat → List Nat → Maybe (List Nat × List Nat)
  taken zero    ns       = just ([] , ns)
  taken (suc n) []       = nothing
  taken (suc n) (g ∷ ns) with taken n ns
  ... | nothing         = nothing
  ... | just (gs , r) = just (g ∷ gs , r)

  wanted : (m : Nat) → List Nat → Maybe (Keys m × List Nat)
  wanted zero    ns       = just (tt , ns)
  wanted (suc m) []       = nothing
  wanted (suc m) (n ∷ ns) with wanted m ns
  ... | nothing         = nothing
  ... | just (ks , r) = just ((key-at n , ks) , r)

  decisions : Nat → List Nat → Maybe (Decisions × List Nat)
  decisions zero    ns           = just ([] , ns)
  decisions (suc p) (n ∷ b ∷ ns) with decisions p ns
  ... | nothing        = nothing
  ... | just (δ , r) = just ((key-at n , bit b) ∷ δ , r)
  decisions (suc p) _            = nothing

  -- The first argument bounds the depth.
  parsed : Nat → List Nat → Maybe (Tree Nat × List Nat)
  parsed (suc d) (0 ∷ v ∷ ns) = just (ret v , ns)
  parsed (suc d) (1 ∷ ns)     = just (fail , ns)
  parsed (suc d) (2 ∷ n ∷ ns) with parsed d ns
  ... | nothing = nothing
  ... | just (l , r) with parsed d r
  ...   | nothing        = nothing
  ...   | just (l′ , r′) = just (choice (key-at n) l l′ , r′)
  parsed _       _            = nothing

  length : {B : Set} → List B → Nat
  length []       = 0
  length (_ ∷ xs) = suc (length xs)

  whole : Nat → List Nat → (m : Nat) → List Nat → Maybe Request
  whole f gs m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
  ...     | just (t , []) = just (request f gs m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (f ∷ n ∷ ns) with taken n ns
  ... | just (gs , m ∷ r) = whole f gs m r
  ... | _                 = nothing
  read _            = nothing

------------------------------------------------------------------------
-- CA26G's passes, with a name for going on with one stopped path, so that it can be counted.
-- They are CA26G's functions by computation alone.

on-for-ends : Nat → Stop A → List (End A)
on-for-ends g s = endsC nothing g (given s) (Stop.key s) (left s) (right s)

on-for-stops : Nat → Stop A → List (Stop A)
on-for-stops g s = stopsC nothing g (given s) (Stop.key s) (left s) (right s)

landed-ends : (Kind A → Bool) → Nat → List (Stop A) → List (End A)
landed-ends want g ss = each ss λ s → map (behind (route s)) (select (λ e → want (snd e)) (on-for-ends g s))

landed-kept : Nat → List (Stop A) → List (Stop A)
landed-kept g ss = each ss λ s → map (below (route s)) (on-for-stops g s)

same-ends : _≡_ {A = (Kind Nat → Bool) → Nat → List (Stop Nat) → List (End Nat)} landed-ends new-ends
same-ends = refl

same-kept : _≡_ {A = Nat → List (Stop Nat) → List (Stop Nat)} landed-kept further
same-kept = refl

------------------------------------------------------------------------

ends-shown : List (End Nat) → String
ends-shown []       = ""
ends-shown (e ∷ es) = end-shown e & ";" & ends-shown es

kept-shown : List (Stop Nat) → String
kept-shown ss = ends-shown (map rerouted ss)

steps-shown : List (News Nat) → (News Nat → String) → String
steps-shown []       show = "\n"
steps-shown (n ∷ ns) show = show n & "|" & steps-shown ns show

last-kept : List (Stop Nat) → List (News Nat) → List (Stop Nat)
last-kept ss []       = ss
last-kept ss (n ∷ ns) = last-kept (kept n) ns

-- What is kept is made once for each increase, for the caller and for the next increase. So it is
-- shared here as it is by a caller of CA26G.
landed-steps : List Nat → List (Stop Nat) → (Nat → List (Stop Nat) → List (Stop Nat) → String) → String
landed-steps []       ss show = "\n"
landed-steps (g ∷ gs) ss show = go (landed-kept g ss)
  where
  go : List (Stop Nat) → String
  go later = show g ss later & "|" & landed-steps gs later show

landed-last : List Nat → List (Stop Nat) → List (Stop Nat)
landed-last []       ss = ss
landed-last (g ∷ gs) ss = landed-last gs (landed-kept g ss)

sizes-shown : List (End Nat) → List (Stop Nat) → String
sizes-shown es ss = primShowNat (length es) & " " & primShowNat (length ss)

table-shown : {m : Nat} → List (Place m Nat) → String
table-shown ps = ends-shown (map snd ps) & "\n"

every-event : List Nat → List (Stop Nat) → String
every-event []       ss = "\n"
every-event (g ∷ gs) ss = go (all-onward g ss)
  where
  go : List (Event Nat) → String
  go es = ends-shown (map end-of es) & "|" & every-event gs (still es)

served : Char → Request → String
served c (request f gs m ws δ t) = by c (stops f δ t)
  where
  rows : List (End Nat) → String
  rows es = each-shown (rows-of m ws δ es)
  by : Char → List (Stop Nat) → String
  by 'c' ss = steps-shown (sequence gs ss) λ n → ends-shown (new n)
  by 'C' ss = landed-steps gs ss λ g s _ → ends-shown (landed-ends settled g s)
  by 'k' ss = kept-shown (last-kept ss (sequence gs ss)) & "\n"
  by 'K' ss = kept-shown (landed-last gs ss) & "\n"
  by 'a' ss = steps-shown (sequence gs ss) λ n → ends-shown (new n) & "/" & kept-shown (kept n)
  by 'A' ss = landed-steps gs ss λ g s later → ends-shown (landed-ends settled g s) & "/" & kept-shown later
  by 's' ss = steps-shown (sequence gs ss) λ n → sizes-shown (new n) (kept n)
  by 'S' ss = landed-steps gs ss λ g s later → sizes-shown (landed-ends settled g s) later
  by 'u' ss = steps-shown (sequence gs ss) λ n → each-shown (new-rows m ws δ n)
  by 'U' ss = landed-steps gs ss λ g s _ → rows (landed-ends settled g s)
  by 'b' ss = steps-shown (sequence gs ss) λ n → each-shown (new-rows m ws δ n) & "/" & each-shown (route-only m ws δ n)
  by 'B' ss = landed-steps gs ss λ g s _ → rows (landed-ends settled g s) & "/" & rows (landed-ends out-of-fuel g s)
  by 'p' ss = table-shown (put-in m ws δ (sequence gs ss) (table m ws f δ t))
  by 'e' ss = every-event gs ss
  by 'x' ss = steps-shown (keeps-old gs ss) λ n → ends-shown (new n)
  by 'y' ss = steps-shown (sequence gs ss) λ n → ends-shown (one-after-other n)
  by _   ss = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) with numbers (suc (length cs)) cs
... | nothing = "not a request\n"
... | just ns with read ns
...   | nothing = "not a request\n"
...   | just q  = served e q

program : String → String
program input = all (lines (primStringToList input))
  where
  all : List (List Char) → String
  all []       = ""
  all (l ∷ ls) = line l & all ls
