{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38O, what each verdict says, for all lines and limits.
--
--   `fine-means`, `too-many-means`, `malformed-means`, `too-long-means`
--   `looks-no-further`     behind one character more than is allowed nothing matters
--   `all-small`, `few`     in a line that is fine, making its numerals makes no number with more digits than are allowed,
--                          and no more numbers than the line has characters
--   `larger`               larger limits never refuse what was fine
--   `stays-malformed`      and never help a numeral that isn't one
module CA38O.Means where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import Agda.Builtin.Nat using (_*_ ; _<_)
open import CA11F.Machine using (length)
open import CA19J.Runs using (≤-trans ; ≤-both)
open import CA21D.Reading using (Read ; number ; too-long ; no-number ; digit ; digits)
open import CA33M.Lengths using (is-below ; isn't-below ; on-right ; up-to)
open import CA38O.Check hiding (too-long)
import CA38O.Check
open import CA38O.Right

private
  no : (n : Nat) → suc n ≤ n → ⊥
  no (suc n) p = no n p

  below-is : (a b : Nat) → suc a ≤ b → (a < b) ≡ true
  below-is zero    (suc b) p = refl
  below-is (suc a) (suc b) p = below-is a b p

  isn't-is : (a b : Nat) → b ≤ a → (a < b) ≡ false
  isn't-is a       zero    p = refl
  isn't-is (suc a) (suc b) p = isn't-is a b p

  -- CA21D's reader with the length of a word as its limit
  never-too-long : (w : List Nat) (n : Nat) → digits (length w) n w ≡ too-long → ⊥
  never-too-long []      n ()
  never-too-long (c ∷ w) n e with digit c
  never-too-long (c ∷ w) n () | nothing
  never-too-long (c ∷ w) n e  | just d = never-too-long w (n * 10 + d) e

  value-is : (w : List Nat) → (Σ Nat λ n → value w ≡ number n) ⊎ (value w ≡ no-number)
  value-is []      = inr refl
  value-is (c ∷ w) = by (value (c ∷ w)) refl
    where
    by : (r : Read) → value (c ∷ w) ≡ r → (Σ Nat λ n → value (c ∷ w) ≡ number n) ⊎ (value (c ∷ w) ≡ no-number)
    by (number n) e = inl (n , e)
    by too-long   e = ⊥-elim (never-too-long (c ∷ w) 0 e)
    by no-number  e = inr e

Good : (most : Nat) → List Nat → Set
Good most w = Σ Nat λ n → (value w ≡ number n) × (suc n ≤ tens most)

Large : (most : Nat) → List Nat → Set
Large most w = Σ Nat λ n → (value w ≡ number n) × (tens most ≤ n)

private
  Is : (most : Nat) → List Nat → Kind → Set
  Is most w good  = Good most w
  Is most w large = Large most w
  Is most w bad   = value w ≡ no-number

  is : (most : Nat) (w : List Nat) → Σ Kind λ k → (kind most (value w) ≡ k) × Is most w k
  is most w = by (value-is w)
    where
    by : _ → Σ Kind λ k → (kind most (value w) ≡ k) × Is most w k
    by (inr e)       = bad , (cong (kind most) e , e)
    by (inl (n , e)) = on (n < tens most) refl
      where
      on : (b : Bool) → (n < tens most) ≡ b → Σ Kind λ k → (kind most (value w) ≡ k) × Is most w k
      on true  p = good  , (trans (cong (kind most) e) (cong sized p) , (n , (e , is-below n (tens most) p)))
      on false p = large , (trans (cong (kind most) e) (cong sized p) , (n , (e , isn't-below n (tens most) p)))

  -- All good; or none bad and one large; or one bad
  Words : (most : Nat) → List (List Nat) → Kind → Set
  Words most ws good  = (w : List Nat) → w ∈ ws → Good most w
  Words most ws large = ((w : List Nat) → w ∈ ws → Σ Nat λ n → value w ≡ number n) × (Σ (List Nat) λ w → (w ∈ ws) × Large most w)
  Words most ws bad   = Σ (List Nat) λ w → (w ∈ ws) × (value w ≡ no-number)

  words-are : (most : Nat) (ws : List (List Nat)) → Words most ws (worst most ws)
  words-are most []       = λ w ()
  words-are most (w ∷ ws) = by (is most w) (worst most ws) (words-are most ws)
    where
    both : {P : List Nat → Set} → P w → ((v : List Nat) → v ∈ ws → P v) → (v : List Nat) → v ∈ w ∷ ws → P v
    both {P} p f v (inl e) = subst P e p
    both     p f v (inr i) = f v i
    there : {P : List Nat → Set} → (Σ (List Nat) λ v → (v ∈ ws) × P v) → Σ (List Nat) λ v → (v ∈ w ∷ ws) × P v
    there (v , (i , p)) = v , (inr i , p)
    Numeral : List Nat → Set
    Numeral v = Σ Nat λ n → value v ≡ number n
    with-kind : (k : Kind) → Is most w k → (l : Kind) → Words most ws l → Words most (w ∷ ws) (worse k l)
    with-kind good  g good  f       = both {Good most} g f
    with-kind good  g large (f , o) = both {Numeral} (fst g , fst (snd g)) f , there {Large most} o
    with-kind good  g bad   o       = there {λ v → value v ≡ no-number} o
    with-kind large g good  f       = both {Numeral} (fst g , fst (snd g)) (λ v i → fst (f v i) , fst (snd (f v i))) , (w , (inl refl , g))
    with-kind large g large (f , o) = both {Numeral} (fst g , fst (snd g)) f , (w , (inl refl , g))
    with-kind large g bad   o       = there {λ v → value v ≡ no-number} o
    with-kind bad   e l     _       = w , (inl refl , e)
    by : (Σ Kind λ k → (kind most (value w) ≡ k) × Is most w k) → (l : Kind) → Words most ws l → Words most (w ∷ ws) (worse (kind most (value w)) l)
    by (k , (e , i)) l f = subst (λ k → Words most (w ∷ ws) (worse k l)) (sym e) (with-kind k i l f)

  -- Either the line is too long, or the numerals decide.
  Decided : (longest most : Nat) → List Nat → Set
  Decided longest most cs = ((check longest most cs ≡ CA38O.Check.too-long) × (suc longest ≤ length cs)) ⊎ ((check longest most cs ≡ said (worst most (numerals cs))) × (length cs ≤ longest))

  cases : (longest most : Nat) (cs : List Nat) → Decided longest most cs
  cases longest most cs = by (longest < length cs) refl
    where
    by : (b : Bool) → (longest < length cs) ≡ b → Decided longest most cs
    by true  e = inl (trans (is-plain most longest cs) (cong (Plainly.by longest most cs) e) , is-below longest (length cs) e)
    by false e = inr (trans (is-plain most longest cs) (cong (Plainly.by longest most cs) e) , isn't-below longest (length cs) e)

module _ (longest most : Nat) (cs : List Nat) where

  -- What a verdict says of the line
  Says : Verdict → Set
  Says fine                 = (length cs ≤ longest) × ((w : List Nat) → w ∈ numerals cs → Good most w)
  Says CA38O.Check.too-long = suc longest ≤ length cs
  Says malformed            = (length cs ≤ longest) × (Σ (List Nat) λ w → (w ∈ numerals cs) × (value w ≡ no-number))
  Says too-many-digits      = (length cs ≤ longest) × (((w : List Nat) → w ∈ numerals cs → Σ Nat λ n → value w ≡ number n) × (Σ (List Nat) λ w → (w ∈ numerals cs) × Large most w))

  means : Says (check longest most cs)
  means = by (cases longest most cs)
    where
    of : (k : Kind) → Words most (numerals cs) k → length cs ≤ longest → Says (said k)
    of good  f       p = p , f
    of large (f , o) p = p , (f , o)
    of bad   o       p = p , o
    by : _ → Says (check longest most cs)
    by (inl (e , p)) = subst Says (sym e) p
    by (inr (e , p)) = subst Says (sym e) (of (worst most (numerals cs)) (words-are most (numerals cs)) p)

  fine-means : check longest most cs ≡ fine → Says fine
  fine-means e = subst Says e means

  -- No two of them hold at once. So the verdict is the only one that says something right.
  only-one : (v : Verdict) → Says v → check longest most cs ≡ v
  only-one v s = on (check longest most cs) means v s
    where
    long : suc longest ≤ length cs → length cs ≤ longest → ⊥
    long p q = no longest (≤-trans (suc longest) (length cs) longest p q)
    the : Nat → Read → Nat
    the d (number n) = n
    the d _          = d
    other : {w : List Nat} {n : Nat} → value w ≡ number n → value w ≡ no-number → ⊥
    other e f = is-not (trans (sym e) f)
      where
      is-not : {n : Nat} → number n ≡ no-number → ⊥
      is-not ()
    small-large : (w : List Nat) → Good most w → Large most w → ⊥
    small-large w (n , (e , p)) (m , (f , q)) = no n (≤-trans (suc n) (tens most) n p (subst (tens most ≤_) (cong (the 0) (trans (sym f) e)) q))
    on : (u : Verdict) → Says u → (v : Verdict) → Says v → u ≡ v
    on fine                 s             fine                 t             = refl
    on fine                 (p , f)       CA38O.Check.too-long t             = ⊥-elim (long t p)
    on fine                 (p , f)       malformed            (_ , (w , (i , e))) = ⊥-elim (other {w} (fst (snd (f w i))) e)
    on fine                 (p , f)       too-many-digits      (_ , (_ , (w , (i , l)))) = ⊥-elim (small-large w (f w i) l)
    on CA38O.Check.too-long s             fine                 (p , _)       = ⊥-elim (long s p)
    on CA38O.Check.too-long s             CA38O.Check.too-long t             = refl
    on CA38O.Check.too-long s             malformed            (p , _)       = ⊥-elim (long s p)
    on CA38O.Check.too-long s             too-many-digits      (p , _)       = ⊥-elim (long s p)
    on malformed            (_ , (w , (i , e))) fine           (p , f)       = ⊥-elim (other {w} (fst (snd (f w i))) e)
    on malformed            (p , _)       CA38O.Check.too-long t             = ⊥-elim (long t p)
    on malformed            s             malformed            t             = refl
    on malformed            (_ , (w , (i , e))) too-many-digits (_ , (f , _)) = ⊥-elim (other {w} (snd (f w i)) e)
    on too-many-digits      (_ , (_ , (w , (i , l)))) fine     (p , f)       = ⊥-elim (small-large w (f w i) l)
    on too-many-digits      (p , _)       CA38O.Check.too-long t             = ⊥-elim (long t p)
    on too-many-digits      (_ , (f , _)) malformed            (_ , (w , (i , e))) = ⊥-elim (other {w} (snd (f w i)) e)
    on too-many-digits      s             too-many-digits      t             = refl

looks-no-further : (longest most : Nat) (cs ds : List Nat) → length cs ≡ suc longest → check longest most (cs ++ ds) ≡ CA38O.Check.too-long
looks-no-further longest most cs ds e = only-one longest most (cs ++ ds) CA38O.Check.too-long (subst (_≤ length (cs ++ ds)) e (longer cs))
  where
  longer : (cs : List Nat) → length cs ≤ length (cs ++ ds)
  longer []       = tt
  longer (c ∷ cs) = longer cs

------------------------------------------------------------------------
-- With other limits

private
  tens-more : (k m : Nat) → k ≤ m → tens k ≤ tens m
  tens-more zero    zero    p = tt
  tens-more zero    (suc m) p = ≤-trans 1 (tens m) (10 * tens m) (tens-more zero m tt) (up-to (tens m) (9 * tens m))
  tens-more (suc k) (suc m) p = ten-times 10
    where
    ten-times : (j : Nat) → j * tens k ≤ j * tens m
    ten-times zero    = tt
    ten-times (suc j) = ≤-both (tens k) (tens m) (j * tens k) (j * tens m) (tens-more k m p) (ten-times j)

larger : (longest longest′ most most′ : Nat) (cs : List Nat) → longest ≤ longest′ → most ≤ most′ → check longest most cs ≡ fine → check longest′ most′ cs ≡ fine
larger l l′ d d′ cs p q e = by (fine-means l d cs e)
  where
  by : Says l d cs fine → check l′ d′ cs ≡ fine
  by (r , f) = only-one l′ d′ cs fine (≤-trans (length cs) l l′ r p , λ w i → still {w} (f w i))
    where
    still : {w : List Nat} → Good d w → Good d′ w
    still (n , (e , s)) = n , (e , ≤-trans (suc n) (tens d) (tens d′) s (tens-more d d′ q))

stays-malformed : (longest longest′ most most′ : Nat) (cs : List Nat) → longest ≤ longest′ → check longest most cs ≡ malformed → check longest′ most′ cs ≡ malformed
stays-malformed l l′ d d′ cs p e = by (subst (Says l d cs) e (means l d cs))
  where
  by : Says l d cs malformed → check l′ d′ cs ≡ malformed
  by (r , o) = only-one l′ d′ cs malformed (≤-trans (length cs) l l′ r p , o)

------------------------------------------------------------------------
-- The numbers that are made from a numeral, digit by digit

made : (so-far : Nat) → List Nat → List Nat
made-with : (so-far : Nat) → Maybe Nat → List Nat → List Nat
made n []       = []
made n (c ∷ cs) = made-with n (digit c) cs
made-with n nothing  cs = []
made-with n (just d) cs = (n * 10 + d) ∷ made (n * 10 + d) cs

-- The last one
last-of : Nat → List Nat → Nat
last-of n []       = n
last-of n (k ∷ ks) = last-of k ks

private
  the : Read → Nat
  the (number n) = n
  the _          = 0

  ends-in : (w : List Nat) (n k : Nat) → digits (length w) n w ≡ number k → last-of n (made n w) ≡ k
  ends-in []      n k e = cong the e
  ends-in (c ∷ w) n k e with digit c
  ends-in (c ∷ w) n k () | nothing
  ends-in (c ∷ w) n k e  | just d = ends-in w (n * 10 + d) k e

  up : (n d : Nat) → n ≤ n * 10 + d
  up n d = ≤-trans n (n * 10) (n * 10 + d) (ten n) (up-to (n * 10) d)
    where
    ten : (n : Nat) → n ≤ n * 10
    ten zero    = tt
    ten (suc n) = ≤-trans n (n * 10) (9 + n * 10) (ten n) (on-right (n * 10) {0} {9} tt)

  grows : (w : List Nat) (n : Nat) → n ≤ last-of n (made n w)
  grows []      n = ≤-refl n
  grows (c ∷ w) n with digit c
  ... | nothing = ≤-refl n
  ... | just d  = ≤-trans n (n * 10 + d) (last-of (n * 10 + d) (made (n * 10 + d) w)) (up n d) (grows w (n * 10 + d))

  up-to-last : (w : List Nat) (n x : Nat) → x ∈ made n w → x ≤ last-of n (made n w)
  up-to-last (c ∷ w) n x i with digit c
  up-to-last (c ∷ w) n x ()      | nothing
  up-to-last (c ∷ w) n x (inl e) | just d = subst (_≤ last-of (n * 10 + d) (made (n * 10 + d) w)) e (grows w (n * 10 + d))
  up-to-last (c ∷ w) n x (inr i) | just d = up-to-last w (n * 10 + d) x i

  one-each : (w : List Nat) (n : Nat) → length (made n w) ≤ length w
  one-each []      n = tt
  one-each (c ∷ w) n with digit c
  ... | nothing = tt
  ... | just d  = one-each w (n * 10 + d)

made-is : (w : List Nat) (n : Nat) → value w ≡ number n → last-of 0 (made 0 w) ≡ n
made-is []      n ()
made-is (c ∷ w) n e = ends-in (c ∷ w) 0 n e

all-made : List Nat → List Nat
all-made cs = of (numerals cs)
  module Made where
  of : List (List Nat) → List Nat
  of []       = []
  of (w ∷ ws) = made 0 w ++ of ws

all-small : (longest most : Nat) (cs : List Nat) → check longest most cs ≡ fine → (x : Nat) → x ∈ all-made cs → suc x ≤ tens most
all-small longest most cs e x = on (numerals cs) (snd (fine-means longest most cs e))
  where
  which : (xs ys : List Nat) → x ∈ xs ++ ys → (x ∈ xs) ⊎ (x ∈ ys)
  which []       ys i       = inr i
  which (_ ∷ xs) ys (inl e) = inl (inl e)
  which (_ ∷ xs) ys (inr i) = by (which xs ys i)
    where
    by : _ → _
    by (inl i) = inl (inr i)
    by (inr i) = inr i
  on : (ws : List (List Nat)) → ((w : List Nat) → w ∈ ws → Good most w) → x ∈ Made.of cs ws → suc x ≤ tens most
  on (w ∷ ws) f i = by (which (made 0 w) (Made.of cs ws) i) (f w (inl refl))
    where
    by : (x ∈ made 0 w) ⊎ (x ∈ Made.of cs ws) → Good most w → suc x ≤ tens most
    by (inl i) (n , (e , p)) = ≤-trans (suc x) (suc n) (tens most) (subst (x ≤_) (made-is w n e) (up-to-last w 0 x i)) p
    by (inr i) _             = on ws (λ v i → f v (inr i)) i

-- Also where a numeral is no numeral
few : (cs : List Nat) → length (all-made cs) ≤ length cs
few cs = ≤-trans (length (Made.of cs (numerals cs))) (total (numerals cs)) (length cs) (each (numerals cs))
      (≤-trans (total (numerals cs)) (length (fst (split cs)) + total (numerals cs)) (length cs) (on-right (total (numerals cs)) {0} {length (fst (split cs))} tt) (parts cs))
  where
  total : List (List Nat) → Nat
  total []       = 0
  total (w ∷ ws) = length w + total ws
  joined : (xs ys : List Nat) → length (xs ++ ys) ≡ length xs + length ys
  joined []       ys = refl
  joined (_ ∷ xs) ys = cong suc (joined xs ys)
  each : (ws : List (List Nat)) → length (Made.of cs ws) ≤ total ws
  each []       = tt
  each (w ∷ ws) = subst (_≤ length w + total ws) (sym (joined (made 0 w) (Made.of cs ws))) (≤-both (length (made 0 w)) (length w) (length (Made.of cs ws)) (total ws) (one-each w 0) (each ws))
  parts : (cs : List Nat) → length (fst (split cs)) + total (snd (split cs)) ≤ length cs
  parts []       = tt
  parts (c ∷ cs) with blank c
  ... | true  = ≤-suc (length (fst (split cs)) + total (snd (split cs))) (length cs) (parts cs)
  ... | false = parts cs
