{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   d    CA33D's test, with a class for each block: the verdict on what is known by position, an answer to
--        each question that it lacks, and the verdict again
--   h    the same with this step's test. It doesn't look at the classes.
--   D, H the first verdict only
--   v    CA32R's client with those earlier blocks that gain, and CA33D's verdict for the ledger in the end
--   w    the same with this step's verdict
--   g    the same client and no verdict
-- The first number is how many solves lie between two looks at the limits (0: only between the
-- rounds). Then come the parts with their number first, the family as in CA31R.Program, and a class
-- for each block, 0 to 2. Only g, v and w look at the first two.
--   A verdict is 0 and the number, or 1, the blocks that it names and how many more such groups there are,
-- or 2 and how many pairs and how many triples are lacking. For d and h how many answers were given
-- comes between the two. For g, v and w first the best limits in the end, and how many solves were paid.
module CA34H.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Program using (shown)
open import CA31P.Hints using (Hints)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; with-zeros ; all-pairs)
open import CA32E.Right using (answered-with)
open import CA32R.Combined
open import CA33D.Classes renaming (Verdict to Verdict³ ; number-is to number-is³ ; together to together³ ; lacking to lacking³ ; verdict to verdict³) hiding (closed-by ; decided)
open import CA34H.Cliques
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  n : Nat

private
  infixl 4 _then_
  _then_ : {A B : Set} → Maybe (A × List Nat) → (A → List Nat → Maybe B) → Maybe B
  nothing       then f = nothing
  just (x , ns) then f = f x ns

  a-number : List Nat → Maybe (Nat × List Nat)
  a-number []       = nothing
  a-number (n ∷ ns) = just (n , ns)

  name : (w : Nat) → List Nat → Maybe (Var w × List Nat)
  name w ns = a-number ns then λ x ns → found w x ns
    where
    found : (w : Nat) → Nat → List Nat → Maybe (Var w × List Nat)
    found zero    _       ns = nothing
    found (suc w) zero    ns = just (inl tt , ns)
    found (suc w) (suc x) ns = found w x ns then λ y ns → just (inr y , ns)

  -- The last position is read first.
  selection : (w j : Nat) → List Nat → Maybe (Selection w j × List Nat)
  selection w zero    ns = just (tt , ns)
  selection w (suc j) ns = name w ns then λ x ns → selection w j ns then λ s ns → just ((s , x) , ns)

  condition : (w : Nat) → Nat → List Nat → Maybe (Atom w × List Nat)
  condition w 0 ns = name w ns then λ x ns → just (x is false , ns)
  condition w 1 ns = name w ns then λ x ns → just (x is true , ns)
  condition w 2 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≐ y , ns)
  condition w 3 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≢ y , ns)
  condition w _ ns = nothing

  conditions : (w k : Nat) → List Nat → Maybe (Problem w × List Nat)
  conditions w zero    ns = just ([] , ns)
  conditions w (suc k) ns = a-number ns then λ r ns → condition w r ns then λ c ns → conditions w k ns then λ cs ns → just (c ∷ cs , ns)

  a-block : (j : Nat) → List Nat → Maybe (Block j × List Nat)
  a-block j ns = a-number ns then λ w ns → selection w j ns then λ s ns → a-number ns then λ k ns → conditions w k ns then λ cs ns → just (block w s cs , ns)

  a-family : (j n : Nat) → List Nat → Maybe (Family (Block j) n × List Nat)
  a-family j zero    ns = just (tt , ns)
  a-family j (suc n) ns = a-family j n ns then λ as ns → a-block j ns then λ a ns → just ((as , a) , ns)

  -- The parts, and what follows them
  parted : (k : Nat) → List Nat → Maybe (List Nat × List Nat)
  parted zero    ns = just ([] , ns)
  parted (suc k) ns = a-number ns then λ a ns → parted k ns then λ as ns → just (a ∷ as , ns)

  a-class : List Nat → Maybe (Class × List Nat)
  a-class (0 ∷ ns) = just (first , ns)
  a-class (1 ∷ ns) = just (second , ns)
  a-class (2 ∷ ns) = just (third , ns)
  a-class _        = nothing

  the-classes : (n : Nat) → List Nat → Maybe (Family Class n × List Nat)
  the-classes zero    ns = just (tt , ns)
  the-classes (suc n) ns = the-classes n ns then λ cs ns → a-class ns then λ c ns → just ((cs , c) , ns)

-- With a class for each block
data Classed : Set where
  classed : (j n : Nat) → Family (Block j) n → Family Class n → Classed

private
  finished : Classed → List Nat → Maybe Classed
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read-all : List Nat → Maybe Classed
  read-all ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → the-classes n ns then λ cs ns → finished (classed j n as cs) ns

------------------------------------------------------------------------
period-of : Nat → Maybe Nat
period-of zero    = nothing
period-of (suc k) = just k

long : {A : Set} → List A → Nat
long []       = 0
long (_ ∷ xs) = suc (long xs)

how-many : List (Question n) → (pairs triples : Nat) → List Nat → List Nat
how-many []                  p t ns = p ∷ t ∷ ns
how-many (pair _ _ ∷ qs)     p t ns = how-many qs (suc p) t ns
how-many (triple _ _ _ ∷ qs) p t ns = how-many qs p (suc t) ns

as-number : Var n → Nat
as-number {suc n} (inl _) = 0
as-number {suc n} (inr i) = suc (as-number i)

-- What is printed of a verdict, and which questions it names
record Said (n : Nat) : Set where
  constructor says
  field
    printed : List Nat
    lacks   : List (Question n)
open Said

old-test : Family Class n → Family Nat n → Ledger n → Said n
old-test cs ns t = by (verdict³ cs ns t)
  where
  by : Verdict³ _ → Said _
  by (number-is³ u)         = says (0 ∷ u ∷ []) []
  by (together³ (a , b) ps) = says (1 ∷ as-number a ∷ as-number b ∷ long ps ∷ []) []
  by (lacking³ q qs)        = says (2 ∷ how-many (q ∷ qs) 0 0 []) (q ∷ qs)

new-test : Family Nat n → Ledger n → Said n
new-test ns t = by (verdict ns t)
  where
  by : Verdict _ → Said _
  by (number-is u)              = says (0 ∷ u ∷ []) []
  by (crowded (four a b c e) fs) = says (1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ long fs ∷ []) []
  by (lacking q qs)             = says (2 ∷ how-many (q ∷ qs) 0 0 []) (q ∷ qs)

no-test : Family Nat n → Ledger n → Said n
no-test ns t = says [] []

module _ {j n : Nat} (as : Family (Block j) n) (test : Family Nat n → Ledger n → Said n) where

  with-client : Maybe Nat → List Nat → Hints n → List Nat
  with-client period parts zeros = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = after (C.add-all parts (C.start zeros , 0))
      where
      module C = Combined if-gaining joint tuples as ns upper-first period
      all : List Nat → Nat
      all []       = 0
      all (p ∷ ps) = p + all ps
      after : C.Client × Nat → List Nat
      after (c , left) = lowest (C.best c) ∷ highest (C.best c) ∷ (all parts - left) ∷ printed (test ns (C.ledger-of c))

  -- What is known by position only
  first-verdict : Hints n → List Nat
  first-verdict zeros = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = printed (test ns (with-zeros zeros (fresh ns)))

  what-is-lacking : Hints n → List Nat
  what-is-lacking zeros = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = go (with-zeros zeros (fresh ns))
      where
      go : Ledger n → List Nat
      go t = by (test ns t)
        where
        by : Said n → List Nat
        by v = printed v ++ (long (lacks v) ∷ printed (test ns (answered-with joint tuples as ns (lacks v) t)))

zeros-of : {j : Nat} → Family (Block j) n → Hints n
zeros-of {n = n} as = Zeros.proved by-position as (all-pairs n)

served : Char → (period : Nat) → List Nat → Classed → String
served 'g' p parts (classed j n as cs) = shown (with-client as no-test       (period-of p) parts (zeros-of as))
served 'v' p parts (classed j n as cs) = shown (with-client as (old-test cs) (period-of p) parts (zeros-of as))
served 'w' p parts (classed j n as cs) = shown (with-client as new-test      (period-of p) parts (zeros-of as))
served 'd' _ _     (classed j n as cs) = shown (what-is-lacking as (old-test cs) (zeros-of as))
served 'h' _ _     (classed j n as cs) = shown (what-is-lacking as new-test      (zeros-of as))
served 'D' _ _     (classed j n as cs) = shown (first-verdict as (old-test cs) (zeros-of as))
served 'H' _ _     (classed j n as cs) = shown (first-verdict as new-test      (zeros-of as))
served _   _ _     _                   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : Nat → List Nat → Maybe Classed → String
  answered p parts nothing  = "not a request\n"
  answered p parts (just q) = served e p parts q

  after-the-parts : Nat → Maybe (List Nat × List Nat) → String
  after-the-parts p nothing             = "not a request\n"
  after-the-parts p (just (parts , ns)) = answered p parts (read-all ns)

  by : Maybe (List Nat) → String
  by (just (p ∷ k ∷ ns)) = after-the-parts p (parted k ns)
  by _                   = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
