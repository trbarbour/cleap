{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31O, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task><page> <t> <b> <c> <fuel> <start> <at> <k> <length> <length> ...`, for coins of 1 and 2.
--
--   task   r  the pages of these lengths are read one by one. The rows of each are printed, and the end
--          c  the same, but only the number of pages and rows is printed, and the end
--          j  all pages are joined, and the long page is checked once. The number of rows and the end
--          f  the lengths are two, the pages that are allowed and the length of each. They are asked for as
--             long as there are rows, and it prints as c
--   page   what is wrong with the page that starts at number `at`, as in CA29O.Program with its k: g is right
module CA31O.Program where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import Asking using (_&_ ; number)
open import CA13D.General using (size)
open import CA22M.Program using (words ; only)
open import CA29O.Page
open import CA29O.Program using (want ; made ; given)
open import CA30O.Join using (Joined ; joined-as ; other-query ; not-next)
open import CA31O.Sequence
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_==_)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Asked : Set where
  constructor asked
  field t b c fuel start from k : Nat
        kind : Char

module _ (a : Asked) where
  open Asked a

  -- The page for a question, with the change if it is the one
  answer : Question → Page
  answer (asks _ _ _ _ _ s n) = by (s == from)
    where
    by : Bool → Page
    by true  = given kind t b c fuel s n k
    by false = made t b c fuel s n

  -- Each starts where the right page before it ends.
  in-turn : (s : Nat) → List Nat → List (Nat × Page)
  in-turn s []       = []
  in-turn s (n ∷ ns) = (n , answer (want t b c fuel s n)) ∷ in-turn (next-of (made t b c fuel s n)) ns
    where
    next-of : Page → Nat
    next-of (page _ _ next _ _) = next

named : Refusal → String
named other-question = "question\n"
named too-long       = "long\n"
named wrong-row      = "row\n"
named wrong-next     = "next\n"
named wrong-status   = "status\n"
named too-short      = "short\n"
named wrong-more     = "more\n"

rows-shown : List Row → String
rows-shown []             = "; "
rows-shown ((x , y) ∷ vs) = primShowNat x & "," & primShowNat y & " " & rows-shown vs

end-shown : So-far → String
end-shown (so-far (asks _ _ _ _ _ start most) next m s) = primShowNat start & "+" & primShowNat most & " " & primShowNat next & following m & ending s
  where
  following : Bool → String
  following true  = " more"
  following false = " none"
  ending : _ → String
  ending cut       = " cut\n"
  ending exhausted = " exhausted\n"

counts-shown : (pages rows : Nat) → String
counts-shown n m = primShowNat n & " " & primShowNat m & " "

shown : Reading → String
shown (vs then r) = rows-shown vs & shown r
shown (ends s)    = end-shown s
shown (wrong r)   = named r

count : (pages rows : Nat) → Reading → String
count n m (vs then r) = with-more (size vs + m)
  where
  with-more : Nat → String
  with-more zero    = count (suc n) zero r
  with-more (suc m) = count (suc n) (suc m) r
count n m (ends s)    = counts-shown n m & end-shown s
count n m (wrong r)   = counts-shown n m & named r

count-fetched : (pages rows : Nat) → Fetching → String
count-fetched n m (vs then r) = with-more (size vs + m)
  where
  with-more : Nat → String
  with-more zero    = count-fetched (suc n) zero r
  with-more (suc m) = count-fetched (suc n) (suc m) r
count-fetched n m (no-more-rows s)   = counts-shown n m & "all " & end-shown s
count-fetched n m (more-rows s)      = counts-shown n m & "allowed " & end-shown s
count-fetched n m (standing-still s) = counts-shown n m & "still " & end-shown s
count-fetched n m (wrong r)          = counts-shown n m & named r

opened-shown : (Reading → String) → Opened → String
opened-shown f (opened r)     = f r
opened-shown f (not-opened r) = "at the start " & named r

total : List Nat → Nat
total []       = 0
total (n ∷ ns) = n + total ns

pages-in : List (Nat × Page) → List Page
pages-in []             = []
pages-in ((_ , h) ∷ hs) = h ∷ pages-in hs

join-shown : Question → Joined → String
join-shown q (joined-as l) = by (verdict q l)
  where
  by : Maybe Refusal → String
  by nothing  = primShowNat (size (rows-of l)) & " " & end-shown (without-rows l)
  by (just r) = named r
join-shown q other-query = "query\n"
join-shown q not-next    = "gap\n"

respond : Char → Asked → List Nat → String
respond 'r' a@(asked t b c fuel start _ _ _) ns = opened-shown shown (from-start 0 t b c fuel start (made t b c fuel start 0) (in-turn a start ns))
respond 'c' a@(asked t b c fuel start _ _ _) ns = opened-shown (count 0 0) (from-start 0 t b c fuel start (made t b c fuel start 0) (in-turn a start ns))
respond 'j' a@(asked t b c fuel start _ _ _) ns = join-shown (want t b c fuel start (total ns)) (all-joined (made t b c fuel start 0) (pages-in (in-turn a start ns)))
respond 'f' a@(asked t b c fuel start _ _ _) (pages ∷ grant ∷ []) = count-fetched 0 0 (fetch (answer a) pages grant (without-rows (made t b c fuel start 0)))
respond _   _ _ = "not a request\n"

all-numbers : List (List Char) → Maybe (List Nat)
all-numbers []       = just []
all-numbers (w ∷ ws) with only (number w) | all-numbers ws
... | just n | just ns = just (n ∷ ns)
... | _      | _       = nothing

program : String → String
program line = by-words (words (primStringToList line))
  where
  by-words : List (List Char) → String
  by-words ((task ∷ g ∷ []) ∷ ws) with all-numbers ws
  ... | just (t ∷ b ∷ c ∷ fuel ∷ start ∷ from ∷ k ∷ ns) = respond task (asked t b c fuel start from k g) ns
  ... | _ = "not a request\n"
  by-words _ = "not a request\n"
