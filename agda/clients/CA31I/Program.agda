{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31I, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter, the size of a page, and the numbers of
-- CA29C's program: how many answers at most, the fuel, the first decisions, the plan. The answers are read page
-- by page, and before each page but the first the reader is
--   k    kept, with its index
--   r    made again from its place
--   s    made again from its slip, which is compared with the request first
--   l    kept, but it is CA23G's landed reader with its list
--   z    back at the first state, which is kept, and the answers that were seen are passed over
--   x    wrong on purpose: `r`, but the newest of the first decisions has changed, and nothing is compared
-- The others print one item for each such return:
--   t    the status of what is left, from the reader that is kept and from the one that is made again
--   w    the names' steps to write the index again
--   u    whether a slip is admitted, and whether it still is after the newest first decision has changed
--   m n o   one answer. First all readers are collected, and then they are asked, the last one first:
--           kept, as places, and kept with CA23G's list
module CA31I.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; Status ; exhausted ; cut)
open import CA12D.Program using (lines)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA19B.Plan
import CA23G.Reader as List-read
open import CA23F.Program using (numbers ; one ; _>>=_)
open import CA23G.Cursor using (later-on)
import CA29C.Program as CA29C
open import CA30I.Cost using (making)
open import CA30I.Known using (known)
open import CA30I.Reader
open import CA31I.Cost using (along)
open import CA31I.Place
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

------------------------------------------------------------------------
-- A place is worked out in full before the state is let go. Else it would hold on to the state.

ones : List Bool → Nat
ones []           = 0
ones (true ∷ bs)  = suc (ones bs)
ones (false ∷ bs) = ones bs

in-route : Route → Nat
in-route []            = 0
in-route ((i , b) ∷ π) = ones (b ∷ i) + in-route π

after-that : {A : Set} → Nat → A → A
after-that zero    x = x
after-that (suc _) x = x

whole-place : {A : Set} {f : Nat} {δ : Decisions} {p : Plan String} → Place f δ p → A → A
whole-place x = after-that (in-route (choices x) + ones (row x))

------------------------------------------------------------------------
-- Any reader, page by page. `again` gets how many answers were seen.

module _ {S : Set} (show : S → String) (next : S → Maybe S) (again : Nat → S → Maybe S) (page : Nat) where

  paged : Nat → Nat → Nat → Maybe S → String
  paged zero    seen left    _        = "\n"
  paged (suc q) seen left    nothing  = "\n"
  paged (suc q) seen (suc k) (just s) = show s & paged q (suc seen) k (next s)
  paged (suc q) seen zero    (just s) = by (again seen s)
    where
    by : Maybe S → String
    by nothing  = "lost\n"
    by (just s) = show s & paged q (suc seen) page (next s)

module _ {S X : Set} (next : S → Maybe S) (item : S → (X → List X) → List X) (page : Nat) where

  -- The states before each page but the first, the last one first
  returns : Nat → Nat → List X → Maybe S → List X
  returns zero    left    xs _        = xs
  returns (suc q) left    xs nothing  = xs
  returns (suc q) (suc k) xs (just s) = returns q k xs (next s)
  returns (suc q) zero    xs (just s) = go (item s (λ x → x ∷ xs)) (next s)
    where
    go : List X → Maybe S → List X
    go []       _ = []
    go (y ∷ ys) m = returns q page (y ∷ ys) m

------------------------------------------------------------------------

flipped : Decisions → Decisions
flipped []                = []
flipped ((i , true) ∷ δ)  = (i , false) ∷ δ
flipped ((i , false) ∷ δ) = (i , true) ∷ δ

all-of : List String → String
all-of []       = "\n"
all-of (s ∷ ss) = s & all-of ss

shown? : {S : Set} → (S → String) → Maybe S → String
shown? show nothing  = "lost "
shown? show (just s) = show s

letter : Status → String
letter exhausted = "e"
letter cut       = "c"

number? : Nat → Maybe Nat → String
number? k nothing  = "lost "
number? k (just w) = primShowNat (k + w) & " "

yes : {X : Set} → Maybe X → String
yes nothing  = "n"
yes (just _) = "y"

module _ (page q f : Nat) (δ : Decisions) (p : Plan String) where

  State : Set
  State = At {String} f

  begin : Maybe State
  begin = seek f (blocks f δ p)

  by-place by-slip changed : State → Maybe State
  by-place s = by (save f δ p s)
    where
    by : Place f δ p → Maybe State
    by x = whole-place x (back f δ p x)
  by-slip s = by (save f δ p s)
    where
    by : Place f δ p → Maybe State
    by x = whole-place x (admit f δ p (written-out f δ x) >>= back f δ p)
  changed s = by (save f δ p s)
    where
    by : Place f δ p → Maybe State
    by x = whole-place x (back f (flipped δ) p (place (choices x) (row x)))

  asked : (Nat → State → Maybe State) → String
  asked again = paged (shown f) (after f) again page q 0 (suc page) begin

  items : {X : Set} → (State → (X → List X) → List X) → List X
  items item = returns (after f) item page q (suc page) [] begin

  printed : {X : Set} → (X → String) → List X → String
  printed h []       = "\n"
  printed h (x ∷ xs) = h x & printed h xs

  in-order : {X : Set} → List X → List X → List X
  in-order []       ys = ys
  in-order (x ∷ xs) ys = in-order xs (x ∷ ys)

  told : (State → String) → String
  told h = printed (λ x → x) (in-order (items (λ s put → put (h s))) [])

  row-worked-out : {X : Set} → State → X → X
  row-worked-out (at-row r σ ρ rs) = after-that (ones (cells (width r) ρ))

  listed-row : {X : Set} → List-read.At {String} f δ → X → X
  listed-row (List-read.at β σ ρ βs) = after-that (ones (cells (width′ β) ρ))
    where open Branch renaming (width to width′)

  answer : Char → String
  answer 'k' = asked λ _ s → just s
  answer 'r' = asked λ _ → by-place
  answer 's' = asked λ _ → by-slip
  answer 'z' = asked λ seen _ → later-on (shown f) (after f) seen begin
  answer 'x' = asked λ _ → changed
  answer 'l' = paged (List-read.shown f δ) (List-read.after f δ) (λ _ s → just s) page q 0 (suc page) (List-read.start-reading f δ p)
  answer 't' = told λ s → letter (still f s) & shown? (λ s → letter (still f s)) (by-place s) & " "
  answer 'w' = told λ s → number? (making δ) (along (known δ) p (choices (save f δ p s)))
  answer 'u' = told λ s → yes (admit f δ p (written-out f δ (save f δ p s))) & yes (admit f (flipped δ) p (written-out f δ (save f δ p s))) & " "
  answer 'm' = printed (shown f) (items λ s put → row-worked-out s (put s))
  answer 'n' = printed (λ x → shown? (shown f) (back f δ p x)) (items λ s put → by put (save f δ p s))
    where
    by : (Place f δ p → List (Place f δ p)) → Place f δ p → List (Place f δ p)
    by put x = whole-place x (put x)
  answer 'o' = printed (List-read.shown f δ) (returns (List-read.after f δ) (λ s put → listed-row s (put s)) page q (suc page) [] (List-read.start-reading f δ p))
  answer _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = served (numbers (suc (size cs)) cs >>= one)
  where
  given : Nat → Maybe CA29C.Request → String
  given (suc page) (just (CA29C.request q f δ p)) = answer page q f δ p e
  given _          _                              = "not a request\n"
  served : Maybe (Nat × List Nat) → String
  served nothing          = "not a request\n"
  served (just (c , ns)) = given c (CA29C.whole ns)

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
