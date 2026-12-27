{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29O, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task><page> <t> <b> <c> <fuel> <start> <most> <k>`, for coins of 1 and 2.
--
--   task    v  the verdict on the page: ok, or the test that fails
--           l  ok or no, by making the slice from arithmetic and comparing it
--           p  the page itself, with every row
--           r  the page only made, and its rows counted
--   page    g  the right one, by arithmetic      s  the right one, from the generated search
--           d  with row number k twice, in place of the next one
--           m  without row number k, and with the one after it at the end if there is one
--           o  with k rows more than were asked for      h  without its last row
--           n  with the next number 1 too great          e  with the other word on more rows
--           z  with the other status                     f  for 1 more fuel    q  for 1 more to pay
module CA29O.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome)
open import Asking using (_&_)
open import CA11H.Workload using (tied; result)
open import CA12D.Program using (numbers)
open import CA13D.Arithmetic using (_≤ᵇ_; _-_)
open import CA13D.Draws using (ended)
open import CA13D.General using (pays; size)
open import CA13D.Threshold using (Span; none; span; affordable)
open import CA25M.Updates using (new-coins)
open import CA28K.Check using (opposite; same-status)
open import CA29O.Page
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_==_)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

want : (t b c fuel start most : Nat) → Question
want t b c fuel start most = asks 0 t b c fuel start most

rows-in : Span → Nat
rows-in none         = 0
rows-in (span _ _ n) = n

-- The right page without the rows before it and behind it
made : (t b c fuel start most : Nat) → Page
made t b c fuel start most = from (affordable 0 t b c fuel)
  where
  from : Span → Page
  from s = with-rows (take most (pays 1 t (new-coins start s)))
    where
    with-rows : List (Nat × Nat) → Page
    with-rows vs = page (want t b c fuel start most) vs (start + size vs) (suc (start + size vs) ≤ᵇ rows-in s) (ended ((b + c) ≤ᵇ fuel))

------------------------------------------------------------------------
-- Changed pages

row-again row-out : Nat → List (Nat × Nat) → List (Nat × Nat)
row-again n       []           = []
row-again n       (v ∷ [])     = v ∷ []
row-again zero    (v ∷ _ ∷ vs) = v ∷ v ∷ vs
row-again (suc n) (v ∷ w ∷ vs) = v ∷ row-again n (w ∷ vs)
row-out n       []       = []
row-out zero    (v ∷ vs) = vs
row-out (suc n) (v ∷ vs) = v ∷ row-out n vs

other-end : Status → Status
other-end cut       = exhausted
other-end exhausted = cut

with-rows : (List (Nat × Nat) → List (Nat × Nat)) → Page → Page
with-rows f (page q vs n m s) = page q (f vs) n m s

labelled : Question → Page → Page
labelled q (page _ vs n m s) = page q vs n m s

given : Char → (t b c fuel start most k : Nat) → Page
given 's' t b c fuel start most k = cut-out (want t b c fuel start most) (result tied t b c fuel)
given 'd' t b c fuel start most k = with-rows (row-again k) (made t b c fuel start most)
given 'm' t b c fuel start most k = labelled (want t b c fuel start most) (with-rows (row-out k) (made t b c fuel start (suc most)))
given 'o' t b c fuel start most k = labelled (want t b c fuel start most) (made t b c fuel start (most + k))
given 'h' t b c fuel start most k = labelled (want t b c fuel start most) (made t b c fuel start (most - 1))
given 'n' t b c fuel start most k with made t b c fuel start most
... | page q vs n m s = page q vs (suc n) m s
given 'e' t b c fuel start most k with made t b c fuel start most
... | page q vs n m s = page q vs n (opposite m) s
given 'z' t b c fuel start most k with made t b c fuel start most
... | page q vs n m s = page q vs n m (other-end s)
given 'f' t b c fuel start most k = made t b c (suc fuel) start most
given 'q' t b c fuel start most k = made (suc t) b c fuel start most
given _   t b c fuel start most k = made t b c fuel start most

------------------------------------------------------------------------
-- What is said

named : Maybe Refusal → String
named nothing               = "ok\n"
named (just other-question) = "question\n"
named (just too-long)       = "long\n"
named (just wrong-row)      = "row\n"
named (just wrong-next)     = "next\n"
named (just wrong-status)   = "status\n"
named (just too-short)      = "short\n"
named (just wrong-more)     = "more\n"

same-rows : List (Nat × Nat) → List (Nat × Nat) → Bool
same-rows []             []             = true
same-rows []             (_ ∷ _)        = false
same-rows (_ ∷ _)        []             = false
same-rows ((x , y) ∷ vs) ((u , w) ∷ ws) = (x == u) && ((y == w) && same-rows vs ws)

same-page : Page → Page → Bool
same-page (page q vs n m s) (page q′ vs′ n′ m′ s′) = same-question q q′ && (same-rows vs vs′ && ((n == n′) && (same-bool m m′ && same-status s s′)))

yes-no : Bool → String
yes-no true  = "ok\n"
yes-no false = "no\n"

rows-shown : List (Nat × Nat) → String
rows-shown []             = ""
rows-shown ((x , y) ∷ vs) = primShowNat x & "," & primShowNat y & " " & rows-shown vs

shown : Page → String
shown (page _ vs n m s) = rows-shown vs & primShowNat n & more m & end s
  where
  more : Bool → String
  more true  = " more"
  more false = " none"
  end : Status → String
  end cut       = " cut\n"
  end exhausted = " exhausted\n"

only-rows : Page → Nat
only-rows (page _ vs _ _ _) = size vs

respond : Char → Char → Maybe (List Nat) → String
respond 'v' g (just (k ∷ most ∷ start ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = named (verdict (want t b c fuel start most) (given g t b c fuel start most k))
respond 'l' g (just (k ∷ most ∷ start ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = yes-no (same-page (given g t b c fuel start most k) (made t b c fuel start most))
respond 'p' g (just (k ∷ most ∷ start ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = shown (given g t b c fuel start most k)
respond 'r' g (just (k ∷ most ∷ start ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = primShowNat (only-rows (given g t b c fuel start most k)) & "\n"
respond _   _ _                                                = "not a request\n"

-- The numbers arrive with the last one first.
program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (task ∷ g ∷ cs) = respond task g (numbers 7 cs [])
  read _               = "not a request\n"
