{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22F, the part that runs: are the rows of the successful paths, one path after the
-- other, in rising order? Of each part of the tree only its first and last successful row are
-- kept. At a paid split the last one on the left must be before the first one on the right.
-- No list of rows is made, and no proof is here.
module CA22F.Span where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits)

private variable
  A : Set

------------------------------------------------------------------------
-- The first and the last row of a block: a decided key has its bit, and each open key has
-- `false` in the first row and `true` in the last.

or-else : Bool → Maybe Bool → Bool
or-else d (just b) = b
or-else d nothing  = d

edge : Bool → (m : Nat) → Decisions → Keys m → Bits m
edge d zero    ε _        = tt
edge d (suc m) ε (i , is) = or-else d (decided i ε) , edge d m ε is

-- Lexicographic order
less?  : (m : Nat) → Bits m → Bits m → Bool
less?C : Bool → Bool → Bool → Bool
less? zero    _       _       = false
less? (suc m) (a , ρ) (b , ω) = less?C a b (less? m ρ ω)
less?C false true  _ = true
less?C true  false _ = false
less?C false false c = c
less?C true  true  c = c

------------------------------------------------------------------------
-- What is kept of a part of the search

data Span (m : Nat) : Set where
  empty    : Span m                          -- no successful row
  rising   : (first last : Bits m) → Span m  -- in order
  inverted : Span m                          -- not in order

if-less : {m : Nat} → Bool → Bits m → Bits m → Span m
if-less true  a z = rising a z
if-less false a z = inverted

join : {m : Nat} → Span m → Span m → Span m
join empty        s            = s
join inverted     s            = inverted
join (rising a z) empty        = rising a z
join (rising a z) inverted     = inverted
join (rising a z) (rising b y) = if-less (less? _ z b) a y

span  : (m : Nat) → Keys m → Nat → Decisions → Tree A → Span m
spanC : Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Span m
span m ws f δ (ret v)        = rising (edge false m δ ws) (edge true m δ ws)
span m ws f δ fail           = empty
span m ws f δ (choice i l r) = spanC (decided i δ) m ws f δ i l r
spanC (just false) m ws f       δ i l r = span m ws f δ l
spanC (just true)  m ws f       δ i l r = span m ws f δ r
spanC nothing      m ws zero    δ i l r = empty
spanC nothing      m ws (suc f) δ i l r = join (span m ws f ((i , false) ∷ δ) l) (span m ws f ((i , true) ∷ δ) r)

in-order : {m : Nat} → Span m → Bool
in-order empty        = true
in-order (rising _ _) = true
in-order inverted     = false

ordered? : (m : Nat) → Keys m → Nat → Decisions → Tree A → Bool
ordered? m ws f δ t = in-order (span m ws f δ t)
