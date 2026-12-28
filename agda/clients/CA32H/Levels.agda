{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32H, the part that runs: a few levels of CA30H's halved blocks, as a tree that goes from chunk
-- to chunk. A step from a level to the next one chooses one more requested bit, and so halves the
-- blocks' rows. On each way down the tree keeps both halves at most `d` times, by its type. In between
-- it may pass a level with one half only, and then it keeps no more than a number for that level. Where
-- it ends, and where it keeps both halves, it has the blocks that are left there. What isn't in the tree is halved anew and dropped again.
--   There are two ways to use it. The first `d` levels can be kept, the same for all chunks. Or the tree
-- follows the chunks: it keeps both halves where the numbers asked for part. No proof is here.
module CA32H.Levels where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Val)
open import CA14C.Program using (Bits ; map)
open import CA15A.Translate using (row)
open import CA27P.Merge using (Solved ; Weighed ; Later ; weight ; labels ; aside ; going)
open import CA30H.Batch using (Batch ; Next ; lefts ; rights ; divided ; below ; nobody ; at-row)

private variable
  R : Set

------------------------------------------------------------------------
-- 1. What a block carries while `n` unknowns are chosen and `r` are not: a part for each of these

Carried : (n r : Nat) → Set → Set
Carried n zero    X = X
Carried n (suc r) X = Later n (Carried (suc n) r X)

Left : (n r : Nat) → Set → Set
Left n r X = List (Weighed (Carried n r X))

-- `Next` behind the last unknown
Final : (n r : Nat) → Set → Set → Set
Final n zero    X R = Next n X R
Final n (suc r) X R = Final (suc n) r X R

------------------------------------------------------------------------
-- 2. The tree. The number at a step is how many rows the half `false` has.

data Halves (X : Set) : (d n r : Nat) → Set where
  end   : {d n r : Nat} → Left n r X → Halves X d n r
  pass  : {d n r : Nat} → Nat → Bool → Halves X d (suc n) r → Halves X d n (suc r)
  halve : {d n r : Nat} → Nat → Left n (suc r) X → Halves X d (suc n) r → Halves X d (suc n) r → Halves X (suc d) n (suc r)

module _ {X : Set} where

  -- Below the tree, as CA30H's `halved`
  onward : (n r : Nat) → Val n → Left n r X → Final n r X R → Batch Nat (Maybe R)
  onward n zero    θ xs next = next θ xs
  onward n (suc r) θ xs next = sides (going n θ false xs)
    where
    sides : Left (suc n) r X → Batch Nat (Maybe _)
    sides low = divided (below (weight low)) (onward (suc n) r (θ , false) low next) (onward (suc n) r (θ , true) (going n θ true xs) next)

  -- `xs` are the blocks that are left here. They are made only if a number leaves the tree.
  through : {d n r : Nat} → Halves X d n r → Val n → Left n r X → Final n r X R → Batch Nat (Maybe R)
  through {n = n} {r}     (end ys)         θ xs next = onward n r θ ys next
  through {n = n} {suc r} (pass w false t) θ xs next = divided (below w) (through t (θ , false) (going n θ false xs) next) (onward (suc n) r (θ , true) (going n θ true xs) next)
  through {n = n} {suc r} (pass w true t)  θ xs next = divided (below w) (onward (suc n) r (θ , false) (going n θ false xs) next) (through t (θ , true) (going n θ true xs) next)
  through {n = n}         (halve w ys l h) θ xs next = divided (below w) (through l (θ , false) (going n θ false ys) next) (through h (θ , true) (going n θ true ys) next)

  ----------------------------------------------------------------------
  -- 3. The first `d` levels. The halves are thunks, so only what a chunk asks for is made.

  first-levels : (d n r : Nat) → Val n → Left n r X → Halves X d n r
  first-levels zero    n r       θ xs = end xs
  first-levels (suc d) n zero    θ xs = end xs
  first-levels (suc d) n (suc r) θ xs = sides (going n θ false xs)
    where
    sides : Left (suc n) r X → Halves X (suc d) n (suc r)
    sides low = halve (weight low) xs (first-levels d (suc n) r (θ , false) low) (first-levels d (suc n) r (θ , true) (going n θ true xs))

  ----------------------------------------------------------------------
  -- 4. A tree that follows the numbers. Where all go to one side, the level is passed. Where they part,
  -- both halves are kept, or the tree ends if that isn't allowed. One number alone isn't followed: the
  -- next ones would probably leave its way, and only at an end the blocks are at hand.

  followed : (d n r : Nat) → List Nat → Val n → Left n r X → Halves X d n r
  followed d n zero    ks           θ xs = end xs
  followed d n (suc r) []           θ xs = end xs
  followed d n (suc r) (_ ∷ [])     θ xs = end xs
  followed d n (suc r) (i ∷ j ∷ ks) θ xs = sides (going n θ false xs)
    where
    both : (d : Nat) → Nat → Left (suc n) r X → List Nat → List Nat → Halves X d n (suc r)
    both zero    w low ls rs = end xs
    both (suc d) w low ls rs = halve w xs (followed d (suc n) r ls (θ , false) low) (followed d (suc n) r rs (θ , true) (going n θ true xs))
    by : Nat → Left (suc n) r X → List Nat → List Nat → Halves X d n (suc r)
    by w low ls       []       = pass w false (followed d (suc n) r ls (θ , false) low)
    by w low []       (k ∷ rs) = pass w true (followed d (suc n) r (k ∷ rs) (θ , true) (going n θ true xs))
    by w low (l ∷ ls) (k ∷ rs) = both d w low (l ∷ ls) (k ∷ rs)
    with-weight : Left (suc n) r X → Nat → Halves X d n (suc r)
    with-weight low w = by w low (lefts (map (below w) (i ∷ j ∷ ks))) (rights (map (below w) (i ∷ j ∷ ks)))
    sides : Left (suc n) r X → Halves X d n (suc r)
    sides low = with-weight low (weight low)

  -- One time less for both halves. Where none is left, the tree ends.
  lowered : {d n r : Nat} → Halves X d n r → Val n → Left n r X → Halves X (d - 1) n r
  lowered         (end ys)                  θ xs = end ys
  lowered {n = n} (pass w b t)              θ xs = pass w b (lowered t (θ , b) (going n θ b xs))
  lowered         (halve {d = zero} w ys l h)  θ xs = end ys
  lowered {n = n} (halve {d = suc d} w ys l h) θ xs = halve w ys (lowered l (θ , false) (going n θ false ys)) (lowered h (θ , true) (going n θ true ys))

  -- The tree for the next numbers. A half that they don't ask for stays as it is. If some of them leave
  -- a passed level, both halves are kept from there on. If that isn't allowed, the tree ends there.
  updated : {d n r : Nat} → Halves X d n r → List Nat → Val n → Left n r X → Halves X d n r
  updated {d} {n} {r} (end ys) ks θ xs = followed d n r ks θ ys
  updated {d} {n} {suc r} (pass w false t) ks θ xs = by (lefts (map (below w) ks)) (rights (map (below w) ks))
    where
    leaving : {d : Nat} → Halves X d (suc n) r → List Nat → List Nat → Halves X d n (suc r)
    leaving {zero}  t ls rs = end xs
    leaving {suc d} t ls rs = halve w xs (lowered (updated t ls (θ , false) (going n θ false xs)) (θ , false) (going n θ false xs)) (followed d (suc n) r rs (θ , true) (going n θ true xs))
    by : List Nat → List Nat → Halves X d n (suc r)
    by []       []       = pass w false t
    by (l ∷ ls) []       = pass w false (updated t (l ∷ ls) (θ , false) (going n θ false xs))
    by ls       (k ∷ rs) = leaving t ls (k ∷ rs)
  updated {d} {n} {suc r} (pass w true t) ks θ xs = by (lefts (map (below w) ks)) (rights (map (below w) ks))
    where
    leaving : {d : Nat} → Halves X d (suc n) r → List Nat → List Nat → Halves X d n (suc r)
    leaving {zero}  t ls rs = end xs
    leaving {suc d} t ls rs = halve w xs (followed d (suc n) r ls (θ , false) (going n θ false xs)) (lowered (updated t rs (θ , true) (going n θ true xs)) (θ , true) (going n θ true xs))
    by : List Nat → List Nat → Halves X d n (suc r)
    by []       []       = pass w true t
    by []       (k ∷ rs) = pass w true (updated t (k ∷ rs) (θ , true) (going n θ true xs))
    by (l ∷ ls) rs       = leaving t (l ∷ ls) rs
  updated {suc d} {n} {suc r} (halve w ys l h) ks θ xs = by (lefts (map (below w) ks)) (rights (map (below w) ks))
    where
    by : List Nat → List Nat → Halves X (suc d) n (suc r)
    by []       []       = halve w ys l h
    by (k ∷ ls) []       = halve w ys (updated l (k ∷ ls) (θ , false) (going n θ false ys)) h
    by []       (k ∷ rs) = halve w ys l (updated h (k ∷ rs) (θ , true) (going n θ true ys))
    by (j ∷ ls) (k ∷ rs) = halve w ys (updated l (j ∷ ls) (θ , false) (going n θ false ys)) (updated h (k ∷ rs) (θ , true) (going n θ true ys))

  ----------------------------------------------------------------------
  -- 5. The trees for solved blocks. First every unknown is put aside, and then the oldest one is
  -- chosen. The number of all rows and all blocks stay, whatever `d` is.

  Root : (n r : Nat) → Set
  Root zero    r = Nat × Left zero r X
  Root (suc n) r = Root n (suc r)

  Tree : (d n r : Nat) → Set
  Tree d zero    r = Halves X d zero r
  Tree d (suc n) r = Tree d n (suc r)

  root : (n r : Nat) → List (Solved n (Weighed (Carried n r X))) → Root n r
  root zero    r bs = weight (labels bs) , labels bs
  root (suc n) r bs = root n (suc r) (map aside bs)

  answers : (d n r : Nat) → Root n r → Tree d n r → Final n r X R → Batch Nat (Maybe R)
  answers d zero    r (w , xs) t next = divided (below w) (through t tt xs next) nobody
  answers d (suc n) r R        t next = answers d n (suc r) R t next

  top-levels : (d n r : Nat) → Root n r → Tree d n r
  top-levels d zero    r (_ , xs) = first-levels d zero r tt xs
  top-levels d (suc n) r R        = top-levels d n (suc r) R

  -- No level is kept yet.
  no-levels : (d n r : Nat) → Root n r → Tree d n r
  no-levels d zero    r (_ , xs) = end xs
  no-levels d (suc n) r R        = no-levels d n (suc r) R

  next-tree : (d n r : Nat) → Root n r → Tree d n r → List Nat → Tree d n r
  next-tree d zero    r (w , xs) t ks = by (lefts (map (below w) ks))
    where
    by : List Nat → Halves X d zero r
    by []       = t
    by (k ∷ ks) = updated t (k ∷ ks) tt xs
  next-tree d (suc n) r R t ks = next-tree d n (suc r) R t ks

  -- CA30H's `rows-of`, with a tree
  rows-from : (d m : Nat) → Root m zero → Tree d m zero → Batch Nat (Maybe (Bits m × X))
  rows-from d m R t = answers d m zero R t λ θ → at-row (row m θ)
