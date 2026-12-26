{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23E, closed cases with results written by hand, and wrong ways to follow a row refuted.
module CA23E.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (won ; lost ; halted ; ends)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; three ; mixed ; again)
open import CA20C.Order using (by-path)
open import CA21G.Position using (selected)
open import CA21G.Controls using (first ; wide ; drawn ; binary)
open import CA23E.Carry
open import CA23E.Block
open import CA23E.Wins
open import CA23E.Looks

private variable
  A : Set

module _ (m : Nat) (ws : Keys m) (f g : Nat) (t : Tree A) where

  new old : Nat → List (Maybe Nat)
  new n = map (carried m ws f g [] t) (first n)
  old n = map (carried-back m ws f g [] t) (first n)

------------------------------------------------------------------------
-- 1. The review's three bits. With one unit, x is paid and both sides are halted, so the
-- rows of a side stand in the table's order. The second unit draws z on the true side, and
-- z is the last key of the request.

three-new : new 3 xyz 1 1 (tree three) 9 ≡ just 0 ∷ just 1 ∷ just 2 ∷ just 3 ∷ just 4 ∷ just 6 ∷ just 5 ∷ just 7 ∷ nothing ∷ []
three-new = refl

three-old : old 3 xyz 1 1 (tree three) 9 ≡ just 0 ∷ just 1 ∷ just 2 ∷ just 3 ∷ just 4 ∷ just 6 ∷ just 5 ∷ just 7 ∷ nothing ∷ []
three-old = refl

-- The row at 5 moves to 6. It stays among the four positions from 4 on.
moved-inside : (selected 3 xyz 1 [] (tree three) 5 ≡ just (row true false true , (x , true) ∷ [] , halted))
             × (selected 3 xyz 2 [] (tree three) 6 ≡ just (row true false true , (x , true) ∷ (z , true) ∷ [] , won 3))
             × (start 3 xyz 1 [] (tree three) 5 ≡ 4) × (width 3 xyz 1 [] (tree three) 5 ≡ 4)
moved-inside = refl , refl , refl , refl

-- Wrong: the position never changes.
Unmoved : Set
Unmoved = (t : Tree Nat) (k : Nat) → carry 3 xyz 1 1 [] t k ≡ k
not-unmoved : Unmoved → ⊥
not-unmoved h with h (tree three) 5
... | ()

-- The tree draws z first and then x. The rows move in cycles of three (1, 4, 2 and 3, 5, 6), so
-- the way back isn't the way forward.
turned : Tree Nat
turned = choice z (choice x (ret 1) (ret 2)) (ret 3)

turned-both : (new 3 xyz 0 1 turned 8 ≡ just 0 ∷ just 4 ∷ just 1 ∷ just 5 ∷ just 2 ∷ just 6 ∷ just 3 ∷ just 7 ∷ [])
            × (old 3 xyz 0 1 turned 8 ≡ just 0 ∷ just 2 ∷ just 4 ∷ just 6 ∷ just 1 ∷ just 3 ∷ just 5 ∷ just 7 ∷ [])
turned-both = refl , refl

-- Two increases, one after the other and at once
in-two-steps : (map (λ k → carry 3 xyz 1 1 [] turned (carry 3 xyz 0 1 [] turned k)) (first 8) ≡ map (carry 3 xyz 0 2 [] turned) (first 8))
             × (carry 3 xyz 0 2 [] turned 1 ≡ 4)
in-two-steps = refl , refl

------------------------------------------------------------------------
-- 2. A repeated key, and a key decided before

-- The request names x twice and z once. The tree asks for z first, then for x.
repeats : Tree Nat
repeats = choice z (choice x (ret 1) (ret 2)) (choice x (ret 3) (ret 4))

repeated : (new 3 (x , x , z , tt) 0 1 repeats 5 ≡ just 0 ∷ just 2 ∷ just 1 ∷ just 3 ∷ nothing ∷ [])
         × (selected 3 (x , x , z , tt) 0 [] repeats 1 ≡ just ((false , false , true , tt) , [] , halted))
         × (selected 3 (x , x , z , tt) 1 [] repeats 2 ≡ just ((false , false , true , tt) , (z , true) ∷ [] , halted))
repeated = refl , refl , refl

-- x was decided, so the first unit pays z. Four rows are left.
preset : (map (carried 3 xyz 0 1 ((x , true) ∷ []) (tree three)) (first 5) ≡ just 0 ∷ just 2 ∷ just 1 ∷ just 3 ∷ nothing ∷ [])
       × (selected 3 xyz 1 ((x , true) ∷ []) (tree three) 2 ≡ just (row true false true , (z , true) ∷ [] , won 3))
preset = refl , refl

------------------------------------------------------------------------
-- 3. A failure stays where it was, and its kind stays. Two returns of one value are two
-- blocks, and neither takes a row of the other.

failure : (map (carry 3 xyz 1 2 [] (tree mixed)) (first 4) ≡ first 4)
        × (snd (end-at 3 xyz 1 [] (tree mixed) 3) ≡ lost) × (snd (end-at 3 xyz 3 [] (tree mixed) 3) ≡ lost)
failure = refl , refl , refl

equal-returns : Tree Nat
equal-returns = choice x (ret 7) (choice z (ret 7) (ret 7))

equal : (new 3 xyz 1 1 equal-returns 8 ≡ just 0 ∷ just 1 ∷ just 2 ∷ just 3 ∷ just 4 ∷ just 6 ∷ just 5 ∷ just 7 ∷ [])
      × (map (λ k → snd (end-at 3 xyz 2 [] equal-returns k)) (first 8) ≡ won 7 ∷ won 7 ∷ won 7 ∷ won 7 ∷ won 7 ∷ won 7 ∷ won 7 ∷ won 7 ∷ [])
      × (map (start 3 xyz 2 [] equal-returns) (first 8) ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 4 ∷ 6 ∷ 6 ∷ [])
equal = refl , refl , refl

------------------------------------------------------------------------
-- 4. Among the winners only. The false side is halted, and the true side has won.

late-win : Tree Nat
late-win = choice x (choice y (ret 1) fail) (ret 2)

-- The first winner keeps its position 4. Two rows before it win later, so among the winners
-- it goes from number 0 to number 2, and the old winners' four numbers don't hold them all.
winner : (carry 3 xyz 1 1 [] late-win 4 ≡ 4)
       × (wins-before 3 xyz 1 [] late-win 4 ≡ 0) × (wins-before 3 xyz 2 [] late-win 4 ≡ 2)
       × (gained 3 xyz 1 1 [] late-win 4 ≡ 2)
       × (wins-before 3 xyz 1 [] late-win 7 ≡ 3) × (wins-before 3 xyz 2 [] late-win 7 ≡ 5)
winner = refl , refl , refl , refl , refl , refl

-- Wrong: a winner keeps its number among the winners.
Numbers-stay : Set
Numbers-stay = (t : Tree Nat) (k : Nat) → win-index 3 xyz 2 [] t (carry 3 xyz 1 1 [] t k) ≡ win-index 3 xyz 1 [] t k
not-numbers-stay : Numbers-stay → ⊥
not-numbers-stay h with h late-win 4
... | ()

-- It does if nothing halted stands before it.
number-stays : (gained 3 xyz 1 1 [] (choice x (ret 2) (choice y (ret 1) fail)) 3 ≡ 0)
             × (win-index 3 xyz 2 [] (choice x (ret 2) (choice y (ret 1) fail)) 3 ≡ 3)
number-stays = refl , refl

------------------------------------------------------------------------
-- 5. The request leaves out y. Its row stands twice in the list, and `carry` knows of one.

uncovered : (by-path 1 (x , tt) [] (ends 1 [] (choice y (ret 1) (ret 2))) ≡ (false , tt) ∷ (true , tt) ∷ (false , tt) ∷ (true , tt) ∷ [])
          × (new 1 (x , tt) 0 1 (choice y (ret 1) (ret 2)) 3 ≡ just 0 ∷ just 1 ∷ nothing ∷ [])
uncovered = refl , refl

------------------------------------------------------------------------
-- 6. The nodes that are looked at

-- A line of `n` draws, each with a finished false side, and the last position goes down it
line : Nat → Nat → Tree Nat
line zero    k = ret 0
line (suc n) k = choice (binary k) (ret k) (line n (suc k))

-- Ten units, then one more. The old path has ten paid draws and the halted one.
one-more : (looks-select 12 (wide 12 0) 10 [] (line 12 0) 4095 ≡ 11)
         × (looks-carry 12 (wide 12 0) 10 1 [] (line 12 0) 4095 ≡ 12)
         × (looks-twice 12 (wide 12 0) 10 1 [] (line 12 0) 4095 ≡ 23)
one-more = refl , refl , refl

-- A request of 64 keys, computed inside Agda. The first key that is drawn is number 5.
wide-moves : (carry 64 (wide 64 0) 0 1 [] drawn 9223372036854775807 ≡ 13835058055282163711)
           × (carry 64 (wide 64 0) 0 1 [] drawn 9223372036854775808 ≡ 4611686018427387904)
           × (carry-back 64 (wide 64 0) 0 1 [] drawn 4611686018427387904 ≡ 9223372036854775808)
           × (carried 64 (wide 64 0) 0 1 [] drawn 18446744073709551616 ≡ nothing)
wide-moves = refl , refl , refl , refl
