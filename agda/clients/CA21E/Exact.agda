{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21E, the theorems. Each number is the length of the table of assignments,
-- filtered by the fate of each assignment. The three add up to the whole table. Nothing is
-- halted exactly if the runtime's search is exhausted.
module CA21E.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (to ; from ; from-to ; each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (Tree ; Decisions ; search ; status ; Exhausted)
open import CA14C.Program using (Keys ; Bits ; map ; select ; keep-if)
open import CA14C.Paths using (select-in)
open import CA14C.Project using (size)
open import CA15C.Finite using (size-same) renaming (Once to No-repeats ; size to size′)
open import CA18D.Word using (need)
open import CA19B.Table using (follow ; completions ; how-many ; power)
open import CA20C.Ends
open import CA20C.Partition using (Covers)
open import CA20C.Order using (assignments ; by-path ; permutation ; assignments-once ; by-path-once ; labelled ; own-kind)
open import CA21E.Fates

private variable
  A B : Set

------------------------------------------------------------------------
-- The three fates as tests

wins loses halts : Kind A → Bool
wins (won _) = true
wins lost    = false
wins halted  = false
loses (won _) = false
loses lost    = true
loses halted  = false
halts (won _) = false
halts lost    = false
halts halted  = true

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    zero    = refl
  +-comm zero    (suc b) = cong suc (+-comm zero b)
  +-comm (suc a) b       = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  plus refl refl = refl

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  sizes : (xs : List A) → size xs ≡ size′ xs
  sizes []       = refl
  sizes (x ∷ xs) = cong suc (sizes xs)

  select-++ : (p : A → Bool) (xs ys : List A) → select p (xs ++ ys) ≡ select p xs ++ select p ys
  select-++ p []       ys = refl
  select-++ p (x ∷ xs) ys with p x
  ... | true  = cong (x ∷_) (select-++ p xs ys)
  ... | false = select-++ p xs ys

  -- All members have the label, so the test keeps all or none.
  kept : Bool → Nat → Nat
  kept true  n = n
  kept false n = 0

  select-label : (p : B → Bool) (b : B) (xs : List A) → size (select (λ x → p (snd x)) (map (_, b) xs)) ≡ kept (p b) (size xs)
  select-label p b xs with p b in q
  select-label p b []       | true  = refl
  select-label p b []       | false = refl
  select-label p b (x ∷ xs) | true  rewrite q = cong suc (trans (select-label p b xs) (cong (λ c → kept c (size xs)) q))
  select-label p b (x ∷ xs) | false rewrite q = trans (select-label p b xs) (cong (λ c → kept c (size xs)) q)

  select-map : (p : B → Bool) (g : A → B) (xs : List A) → size (select p (map g xs)) ≡ size (select (λ x → p (g x)) xs)
  select-map p g []       = refl
  select-map p g (x ∷ xs) with p (g x)
  ... | true  = cong suc (select-map p g xs)
  ... | false = select-map p g xs

  select-once : (p : A → Bool) (xs : List A) → No-repeats xs → No-repeats (select p xs)
  select-once p xs o y q r = trans (sym (from-to s q)) (trans (cong (from s) (both (o y _ _) (bit-once _ _))) (from-to s r))
    where
    s = select-in p xs y
    both : {P Q : Set} {a a′ : P} {b b′ : Q} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
    both refl refl = refl
    bit-once : {b : Bool} (e e′ : b ≡ true) → e ≡ e′
    bit-once {b} = Kics.Bag.unique (λ { false false → Kics.Bag.yes refl ; false true → Kics.Bag.no (λ ()) ; true false → Kics.Bag.no (λ ()) ; true true → Kics.Bag.yes refl })

two^-power : (k : Nat) → two^ k ≡ power k
two^-power zero    = refl
two^-power (suc k) = trans (double (two^ k)) (plus (two^-power k) (two^-power k))
  where
  double : (n : Nat) → n * 2 ≡ n + n
  double zero    = refl
  double (suc n) = cong suc (trans (cong suc (double n)) (sym (+-suc n n)))

------------------------------------------------------------------------
-- 1. The sum over the ends of one fate

weights : (Kind A → Bool) → (m : Nat) → Keys m → Decisions → List (End A) → Nat
weights p m ws δ []       = 0
weights p m ws δ (e ∷ es) = kept (p (snd e)) (weight m ws δ e) + weights p m ws δ es

private
  fields : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A))
         → (winning (tally m ws δ es) ≡ weights wins m ws δ es) × (losing (tally m ws δ es) ≡ weights loses m ws δ es) × (halting (tally m ws δ es) ≡ weights halts m ws δ es)
  fields m ws δ [] = refl , refl , refl
  fields m ws δ ((r , won _) ∷ es)  = let a , b , c = fields m ws δ es in cong (weight m ws δ (r , won tt) +_) a , b , c
  fields m ws δ ((r , lost) ∷ es)   = let a , b , c = fields m ws δ es in a , cong (weight m ws δ (r , won tt) +_) b , c
  fields m ws δ ((r , halted) ∷ es) = let a , b , c = fields m ws δ es in a , b , cong (weight m ws δ (r , won tt) +_) c

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) (f : Nat) where

  -- The table, filtered by what happens to each assignment on its own. `own-kind` follows
  -- one assignment and sees no other path.
  with-fate : (Kind A → Bool) → List (Bits m)
  with-fate p = select (λ ρ → p (own-kind m ws δ t h f ρ)) (assignments m ws δ)

  private
    es = ends f δ t
    K = own-kind m ws δ t h f

    in-blocks : (p : Kind A → Bool) (es : List (End A)) → size (select (λ x → p (snd x)) (each es λ e → map (_, snd e) (completions m ws δ (fst e)))) ≡ weights p m ws δ es
    in-blocks p []       = refl
    in-blocks p (e ∷ es) = trans (cong size (select-++ _ (map (_, snd e) (completions m ws δ (fst e))) _)) (trans (size-++ (select _ (map (_, snd e) (completions m ws δ (fst e)))) _)
      (plus (trans (select-label p (snd e) (completions m ws δ (fst e))) (cong (kept (p (snd e))) (trans (how-many m ws δ (fst e)) (sym (two^-power (need m (follow δ (fst e)) ws)))))) (in-blocks p es)))

  one-fate : (p : Kind A → Bool) → weights p m ws δ es ≡ size (with-fate p)
  one-fate p = trans (sym (in-blocks p es)) (trans (cong (λ xs → size (select (λ x → p (snd x)) xs)) (labelled m ws δ t h f)) (trans (select-map (λ x → p (snd x)) (λ ρ → ρ , K ρ) (by-path m ws δ es))
    (trans (sizes _) (trans (size-same _ _ (select-once q _ (by-path-once m ws δ t h f)) (select-once q _ (assignments-once m ws δ t h f)) there back) (sym (sizes _))))))
    where
    q : Bits m → Bool
    q ρ = p (K ρ)
    there : (ρ : Bits m) → ρ ∈ select q (by-path m ws δ es) → ρ ∈ select q (assignments m ws δ)
    there ρ i = let j , k = to (select-in q _ ρ) i in from (select-in q _ ρ) (to (permutation m ws δ t h f ρ) j , k)
    back : (ρ : Bits m) → ρ ∈ select q (assignments m ws δ) → ρ ∈ select q (by-path m ws δ es)
    back ρ i = let j , k = to (select-in q _ ρ) i in from (select-in q _ ρ) (from (permutation m ws δ t h f ρ) j , k)

  ----------------------------------------------------------------------
  -- 2. The three numbers

  won-count : winning (count m ws f δ t) ≡ size (with-fate wins)
  won-count = trans (fst (fields m ws δ es)) (one-fate wins)

  lost-count : losing (count m ws f δ t) ≡ size (with-fate loses)
  lost-count = trans (fst (snd (fields m ws δ es))) (one-fate loses)

  halted-count : halting (count m ws f δ t) ≡ size (with-fate halts)
  halted-count = trans (snd (snd (fields m ws δ es))) (one-fate halts)

  whole-count : winning (count m ws f δ t) + (losing (count m ws f δ t) + halting (count m ws f δ t)) ≡ size (assignments m ws δ)
  whole-count = trans (plus won-count (plus lost-count halted-count)) (split (assignments m ws δ))
    where
    split : (ρs : List (Bits m)) → size (select (λ ρ → wins (K ρ)) ρs) + (size (select (λ ρ → loses (K ρ)) ρs) + size (select (λ ρ → halts (K ρ)) ρs)) ≡ size ρs
    split []       = refl
    split (ρ ∷ ρs) = by (K ρ)
      where
      a = select (λ ρ → wins (K ρ)) ρs
      b = select (λ ρ → loses (K ρ)) ρs
      c = select (λ ρ → halts (K ρ)) ρs
      by : (k : Kind A) → size (keep-if (wins k) ρ a) + (size (keep-if (loses k) ρ b) + size (keep-if (halts k) ρ c)) ≡ suc (size ρs)
      by (won _) = cong suc (split ρs)
      by lost    = trans (+-suc (size a) _) (cong suc (split ρs))
      by halted  = trans (cong (size a +_) (+-suc (size b) _)) (trans (+-suc (size a) _) (cong suc (split ρs)))

  whole-power : winning (count m ws f δ t) + (losing (count m ws f δ t) + halting (count m ws f δ t)) ≡ two^ (need m δ ws)
  whole-power = trans whole-count (trans (how-many m ws δ []) (sym (two^-power (need m δ ws))))

------------------------------------------------------------------------
-- 3. The status. An end always has some weight, so a halted one shows. The request needs
-- not even cover the tree for that.

private
  positive : (k : Nat) → Σ Nat λ n → two^ k ≡ suc n
  positive zero    = 0 , refl
  positive (suc k) = let n , e = positive k in suc (n * 2) , cong (_* 2) e

  no-weight : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) → halting (tally m ws δ es) ≡ 0 → Exhausted (ends-status es)
  no-weight m ws δ []                 e = tt
  no-weight m ws δ ((r , won _) ∷ es) e = no-weight m ws δ es e
  no-weight m ws δ ((r , lost) ∷ es)  e = no-weight m ws δ es e
  no-weight m ws δ ((r , halted) ∷ es) e with positive (need m (follow δ r) ws)
  ... | n , q with trans (sym (cong (_+ halting (tally m ws δ es)) q)) e
  ...   | ()

  no-halt-weight : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) → Exhausted (ends-status es) → halting (tally m ws δ es) ≡ 0
  no-halt-weight m ws δ []                  x = refl
  no-halt-weight m ws δ ((r , won _) ∷ es)  x = no-halt-weight m ws δ es x
  no-halt-weight m ws δ ((r , lost) ∷ es)   x = no-halt-weight m ws δ es x
  no-halt-weight m ws δ ((r , halted) ∷ es) ()

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) where

  zero-exhausted : halting (count m ws f δ t) ≡ 0 → Exhausted (status (search f δ t))
  zero-exhausted e = subst (λ o → Exhausted (status o)) (sym (searched f δ t)) (no-weight m ws δ (ends f δ t) e)

  exhausted-zero : Exhausted (status (search f δ t)) → halting (count m ws f δ t) ≡ 0
  exhausted-zero x = no-halt-weight m ws δ (ends f δ t) (subst (λ o → Exhausted (status o)) (searched f δ t) x)
