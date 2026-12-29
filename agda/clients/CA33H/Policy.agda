{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33H, the part that runs: CA32H's tree of kept levels, with a rule for what gives way. CA32H's
-- tree never drops a half that nobody asks for any more, so old halves can use up all levels. Here the
-- tree is changed for a window: the numbers of the last chunks and of the present one.
--   A half is kept only if at least `u` numbers of the window go to it. Where both halves have
-- so many, both are kept. Where one has, the level is passed to that side, and the other half is
-- dropped with its blocks. Its level is free again, on the same way down. Where none has, the tree
-- ends. So the rule costs one comparison for each number and level that the tree passes. No proof is here.
module CA33H.Policy where

open import Kics.Base
open import CA13H.Language using (Val)
open import CA14C.Program using (map)
open import CA27P.Merge using (weight ; going)
open import CA30H.Batch using (lefts ; rights ; below)
open import CA32H.Levels

-- At least so many. No more than these are looked at.
reaches : {A : Set} → Nat → List A → Bool
reaches zero    _        = true
reaches (suc u) []       = false
reaches (suc u) (_ ∷ ks) = reaches u ks

module _ {X : Set} where

  -- The same levels, where one more would be allowed
  raised : {d n r : Nat} → Halves X d n r → Halves X (suc d) n r
  raised (end ys)       = end ys
  raised (pass w b t)   = pass w b (raised t)
  raised (halve w ys l h) = halve w ys (raised l) (raised h)

  module _ (u : Nat) where

    -- A tree for a window, from nothing
    grown : (d n r : Nat) → List Nat → Val n → Left n r X → Halves X d n r
    grown d n zero    ks θ xs = end xs
    grown d n (suc r) ks θ xs = sides (going n θ false xs)
      where
      by : Nat → Left (suc n) r X → (ls rs : List Nat) → Bool → Bool → Halves X d n (suc r)
      by w low ls rs true  true  = both d
        where
        both : (d : Nat) → Halves X d n (suc r)
        both zero    = end xs
        both (suc d) = halve w xs (grown d (suc n) r ls (θ , false) low) (grown d (suc n) r rs (θ , true) (going n θ true xs))
      by w low ls rs true  false = pass w false (grown d (suc n) r ls (θ , false) low)
      by w low ls rs false true  = pass w true (grown d (suc n) r rs (θ , true) (going n θ true xs))
      by w low ls rs false false = end xs
      parted : Nat → Left (suc n) r X → (ls rs : List Nat) → Halves X d n (suc r)
      parted w low ls rs = by w low ls rs (reaches u ls) (reaches u rs)
      with-weight : Left (suc n) r X → Nat → Halves X d n (suc r)
      with-weight low w = parted w low (lefts (map (below w) ks)) (rights (map (below w) ks))
      sides : Left (suc n) r X → Halves X d n (suc r)
      sides low = with-weight low (weight low)

    -- The tree for the next window. What it still needs isn't made again.
    renewed : {d n : Nat} (r : Nat) → Halves X d n r → List Nat → Val n → Left n r X → Halves X d n r
    renewed {d} {n} r (end ys) ks θ xs = grown d n r ks θ ys
    renewed {d} {n} (suc r) (pass w b t) ks θ xs = parted (lefts (map (below w) ks)) (rights (map (below w) ks))
      where
      -- A number leaves the passed level. The tree below loses a level, and the other half gets its own.
      leaving : (b : Bool) {d : Nat} → Halves X d (suc n) r → List Nat → List Nat → Halves X d n (suc r)
      leaving b     {zero}  t ls rs = end xs
      leaving false {suc d} t ls rs = halve w xs (renewed r (lowered t (θ , false) (going n θ false xs)) ls (θ , false) (going n θ false xs)) (grown d (suc n) r rs (θ , true) (going n θ true xs))
      leaving true  {suc d} t ls rs = halve w xs (grown d (suc n) r ls (θ , false) (going n θ false xs)) (renewed r (lowered t (θ , true) (going n θ true xs)) rs (θ , true) (going n θ true xs))
      -- All go to one side. Is it the one that is kept?
      along : (b c : Bool) → Halves X d (suc n) r → List Nat → Halves X d n (suc r)
      along false false t ks = pass w false (renewed r t ks (θ , false) (going n θ false xs))
      along true  true  t ks = pass w true (renewed r t ks (θ , true) (going n θ true xs))
      along false true  t ks = pass w true (grown d (suc n) r ks (θ , true) (going n θ true xs))
      along true  false t ks = pass w false (grown d (suc n) r ks (θ , false) (going n θ false xs))
      by : (ls rs : List Nat) → Bool → Bool → Halves X d n (suc r)
      by ls rs true  true  = leaving b t ls rs
      by ls rs true  false = along b false t ls
      by ls rs false true  = along b true t rs
      by ls rs false false = end xs
      parted : (ls rs : List Nat) → Halves X d n (suc r)
      parted ls rs = by ls rs (reaches u ls) (reaches u rs)
    renewed {suc d} {n} (suc r) (halve w ys l h) ks θ xs = parted (lefts (map (below w) ks)) (rights (map (below w) ks))
      where
      by : (ls rs : List Nat) → Bool → Bool → Halves X (suc d) n (suc r)
      by ls rs true  true  = halve w ys (renewed r l ls (θ , false) (going n θ false ys)) (renewed r h rs (θ , true) (going n θ true ys))
      by ls rs true  false = pass w false (renewed r (raised l) ls (θ , false) (going n θ false ys))
      by ls rs false true  = pass w true (renewed r (raised h) rs (θ , true) (going n θ true ys))
      by ls rs false false = end ys
      parted : (ls rs : List Nat) → Halves X (suc d) n (suc r)
      parted ls rs = by ls rs (reaches u ls) (reaches u rs)

    -- For the whole tree. Numbers that are too high don't count.
    renewed-tree : (d n r : Nat) → Root {X} n r → Tree {X} d n r → List Nat → Tree {X} d n r
    renewed-tree d zero    r (w , xs) t ks = renewed r t (lefts (map (below w) ks)) tt xs
    renewed-tree d (suc n) r R t ks = renewed-tree d n (suc r) R t ks
