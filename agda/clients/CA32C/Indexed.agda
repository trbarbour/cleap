{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32C, what runs: CA31C's hunt with an index of the decided keys. CA31C keeps a list
-- of decisions for each open part of the tree, and compares each key that it meets with all
-- of them. Here each part has CA19G's index of the same decisions. A new decision makes a new
-- index that shares all but one path with the old one, so the two sides of a choice
-- each have their own.
--
-- The small search that decides several keys at once is left out: this is CA31C's hunt with
-- the number 0 there.
module CA32C.Indexed where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; Tree; ret; choice; fail)
open import CA15E.Assignments using (Assignment)
open import CA19G.Index using (Index; insert; find; first)

private variable
  A : Set

-- An open part of the tree: the decisions on the way to it, itself, and the open keys
record Place (A : Set) : Set where
  constructor place
  field
    table  : Index Bool
    below  : Tree A
    open-n : Nat

-- What one probe comes to: all keys are decided, or a line of parts that it left open
data Come (A : Set) : Set where
  to-path : Index Bool → Come A
  past    : List (Place A) → Come A

-- What a hunt says, with the probes that are left. The index is the path.
data Says : Set where
  path    : Index Bool → Nat → Says
  none    : Nat → Says
  stopped : Says

known : ID → Index Bool → Maybe Bool
known i t = first (find i t)

module _ (g : Assignment) where

  -- The other side joins the parts, before those that lie deeper.
  and-other : Place A → Come A → Come A
  and-other o (to-path t) = to-path t
  and-other o (past os)   = past (o ∷ os)

  probe  : Index Bool → Tree A → Nat → Come A
  walk   : Index Bool → Tree A → Nat → Come A
  chosen : Maybe Bool → Index Bool → ID → Tree A → Tree A → Nat → Come A
  guided : Bool → Index Bool → ID → Tree A → Tree A → Nat → Come A
  probe t T zero    = to-path t
  probe t T (suc m) = walk t T m
  walk t (ret _)        m = past []
  walk t fail           m = past []
  walk t (choice i l r) m = chosen (known i t) t i l r m
  chosen (just false) t i l r m = probe t l (suc m)
  chosen (just true)  t i l r m = probe t r (suc m)
  chosen nothing      t i l r m = guided (g i) t i l r m
  guided false t i l r m = and-other (place (insert i true t) r m) (probe (insert i false t) l m)
  guided true  t i l r m = and-other (place (insert i false t) l m) (probe (insert i true t) r m)

  hunt : Nat → List (Place A) → Says
  next : Nat → List (Place A) → Come A → Says
  hunt n       []                 = none n
  hunt zero    (_ ∷ _)            = stopped
  hunt (suc n) (place t T p ∷ os) = next n os (probe t T p)
  next n os (to-path t) = path t n
  next n os (past left) = hunt n (os ++ left)
