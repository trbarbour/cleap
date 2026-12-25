{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15B, closed cases with results written by hand.
module CA15B.Controls where

open import Kics.Base
open import Kics.Bag using (trans ; sym ; each)
open import Kics.Runtime hiding (run ; _≤_)
open import CA15B.Program
open import CA15B.Regions
open import CA15B.Count
open import CA15B.Link
open import CA15B.Later

x y : Var 2
x = inl tt
y = inr (inl tt)

-- Partial assignments of two bits: `—` is a bit that wasn't read.
pattern — = nothing
pattern F = just false
pattern T = just true
⟪_,_⟫ : Maybe Bool → Maybe Bool → Partial 2
⟪ p , q ⟫ = p , q , tt
⟨_,_⟩ : Bool → Bool → Bits 2
⟨ p , q ⟩ = p , q , tt

key : Keys 2
key (inl _)       = []
key (inr (inl _)) = true ∷ []

key-distinct : Distinct 2 key
key-distinct (inl _)       (inl _)       _ = refl
key-distinct (inl _)       (inr (inl _)) ()
key-distinct (inr (inl _)) (inl _)       ()
key-distinct (inr (inl _)) (inr (inl _)) _ = refl

is : Bool → Bool → Bool
is false b = if b true false
is true  b = b

------------------------------------------------------------------------
-- 1. `if x then y else False`: three successes, four rows, two values

lazy-and : Lazy 2 Bool
lazy-and = read x (leaf false) (read y (leaf false) (leaf true))

lazy-paths : paths 2 2 (none 2) lazy-and
           ≡ (⟪ F , — ⟫ , answer false) ∷ (⟪ T , F ⟫ , answer false) ∷ (⟪ T , T ⟫ , answer true) ∷ []
lazy-paths = refl
lazy-search : search 2 [] (tree 2 key lazy-and) ≡ outcome (false ∷ false ∷ true ∷ []) exhausted
lazy-search = refl
lazy-sizes : map (size-of 2) (paths 2 2 (none 2) lazy-and) ≡ 2 ∷ 1 ∷ 1 ∷ []
lazy-sizes = refl
-- Three rows give `false`, but only two occurrences do.
lazy-counts : (count 2 (passing 2 (is false) lazy-and) (none 2) ≡ 3) × (count 2 (passing 2 (is true) lazy-and) (none 2) ≡ 1)
            × (tally (is false) (answers (search 2 [] (tree 2 key lazy-and))) ≡ 2)
lazy-counts = refl , refl , refl

-- The same function, but both bits are read. The rows are the same and the successes four.
eager-and : Lazy 2 Bool
eager-and = read x (read y (leaf false) (leaf false)) (read y (leaf false) (leaf true))
same-meaning : (ρ : Bits 2) → run 2 eager-and ρ ≡ run 2 lazy-and ρ
same-meaning (false , false , _) = refl
same-meaning (false , true , _)  = refl
same-meaning (true , false , _)  = refl
same-meaning (true , true , _)   = refl
eager-search : search 2 [] (tree 2 key eager-and) ≡ outcome (false ∷ false ∷ false ∷ true ∷ []) exhausted
eager-search = refl

------------------------------------------------------------------------
-- 2. Afterwards, the condition `y = true`

require : {A : Set} → Var 2 → Lazy 2 A → Lazy 2 A
require i t = read i dead t

later : Lazy 2 Bool
later = lazy-and then λ v → require y (leaf v)

-- The first region keeps one of its two rows, the second none, the third its only one.
later-paths : paths 2 2 (none 2) later
            ≡ (⟪ F , F ⟫ , failure) ∷ (⟪ F , T ⟫ , answer false) ∷ (⟪ T , F ⟫ , failure) ∷ (⟪ T , T ⟫ , answer true) ∷ []
later-paths = refl
regions-narrowed : map (narrow 2 y true) (⟪ F , — ⟫ ∷ ⟪ T , F ⟫ ∷ ⟪ T , T ⟫ ∷ []) ≡ just ⟪ F , T ⟫ ∷ nothing ∷ just ⟪ T , T ⟫ ∷ []
regions-narrowed = refl

-- With `false` chosen at once for `y`, the first path's answer is lost.
chosen : settle 2 ⟪ F , — ⟫ ≡ ⟨ false , false ⟩
chosen = refl
answer-lost : (run 2 later (settle 2 ⟪ F , — ⟫) ≡ nothing) × (run 2 later ⟨ false , true ⟩ ≡ just false)
answer-lost = refl , refl
-- The same as a program: it reads `y` too early, and only its `false` side goes on.
hurried : Lazy 2 Bool
hurried = read x (require-false (leaf false)) (read y (leaf false) (leaf true)) then λ v → require y (leaf v)
  where
  require-false : Lazy 2 Bool → Lazy 2 Bool
  require-false t = read y t dead
hurried-search : (search 2 [] (tree 2 key hurried) ≡ outcome (true ∷ []) exhausted)
               × (search 2 [] (tree 2 key later) ≡ outcome (false ∷ true ∷ []) exhausted)
hurried-search = refl , refl

------------------------------------------------------------------------
-- 3. A bit that is read twice, and a path that no row follows

again : Lazy 2 Nat
again = read x (read x (leaf 0) (leaf 1)) (leaf 2)

-- Every way down the program, whether or not its reads fit together
ways : {n : Nat} {A : Set} → Lazy n A → List (List (Var n × Bool) × Maybe A)
ways (leaf a)     = ([] , just a) ∷ []
ways dead         = ([] , nothing) ∷ []
ways (read i l r) = map (λ { (w , a) → (i , false) ∷ w , a }) (ways l) ++ map (λ { (w , a) → (i , true) ∷ w , a }) (ways r)

Fits : (n : Nat) → Bits n → List (Var n × Bool) → Set
Fits n ρ []            = ⊤
Fits n ρ ((i , b) ∷ w) = (at n i ρ ≡ b) × Fits n ρ w

three-ways : ways again ≡ ((x , false) ∷ (x , false) ∷ [] , just 0) ∷ ((x , false) ∷ (x , true) ∷ [] , just 1) ∷ ((x , true) ∷ [] , just 2) ∷ []
three-ways = refl
no-row-fits : (ρ : Bits 2) → Fits 2 ρ ((x , false) ∷ (x , true) ∷ []) → ⊥
no-row-fits (false , _) (_ , () , _)
no-row-fits (true , _)  (() , _)
-- The account has the other two, and the second read costs no fuel.
two-paths : paths 2 1 (none 2) again ≡ (⟪ F , — ⟫ , answer 0) ∷ (⟪ T , — ⟫ , answer 2) ∷ []
two-paths = refl
again-search : (search 1 [] (tree 2 key again) ≡ outcome (0 ∷ 2 ∷ []) exhausted) × (height (tree 2 key again) ≡ 2)
again-search = refl , refl

------------------------------------------------------------------------
-- 4. Failures and unread bits

half-dead : Lazy 2 Nat
half-dead = read x dead (leaf 7)
-- The search doesn't report the failure. Its two rows are in the account.
half-paths : paths 2 1 (none 2) half-dead ≡ (⟪ F , — ⟫ , failure) ∷ (⟪ T , — ⟫ , answer 7) ∷ []
half-paths = refl
half-search : search 1 [] (tree 2 key half-dead) ≡ outcome (7 ∷ []) exhausted
half-search = refl
-- Nothing is read: one success stands for all four rows, and needs no fuel.
unread-all : (paths 2 0 (none 2) (leaf 7) ≡ (⟪ — , — ⟫ , answer 7) ∷ []) × (size-of 2 (⟪ — , — ⟫ , answer 7) ≡ 4)
unread-all = refl , refl

------------------------------------------------------------------------
-- 5. A search that was cut

cut-paths : paths 2 1 (none 2) lazy-and ≡ (⟪ F , — ⟫ , answer false) ∷ (⟪ T , — ⟫ , waiting (read y (leaf false) (leaf true))) ∷ []
cut-paths = refl
cut-search : search 1 [] (tree 2 key lazy-and) ≡ outcome (false ∷ []) cut
cut-search = refl
-- The rows with `false` are two from the answer and one from the path that was stopped.
cut-shares : map (share 2 (is false)) (paths 2 1 (none 2) lazy-and) ≡ 2 ∷ 1 ∷ []
cut-shares = refl
gone-on : each (paths 2 1 (none 2) lazy-and) (onward 2 1) ≡ paths 2 2 (none 2) lazy-and
gone-on = refl

------------------------------------------------------------------------
-- 6. One independent alternative: `7 <|> 7`, beside two bits that nobody reads

doubled : Lazy 3 Nat
doubled = either (leaf 7) (leaf 7)

doubled-paths : paths 3 1 (none 3) doubled ≡ ((F , ⟪ — , — ⟫) , answer 7) ∷ ((T , ⟪ — , — ⟫) , answer 7) ∷ []
doubled-paths = refl

-- Without the label the two regions are the same, all four rows. Their sizes add up to eight.
first second : (ρ : Bits 2) → Forgotten 2 ρ (paths 3 1 (none 3) doubled)
first  (_ , _ , _) = _ , inl refl , tt , tt , tt
second (_ , _ , _) = _ , inr (inl refl) , tt , tt , tt
two-owners : (ρ : Bits 2) → first ρ ≡ second ρ → ⊥
two-owners (_ , _ , _) ()
too-many : (sum (λ { ((_ , σ) , _) → twice^ (free 2 σ) }) (paths 3 1 (none 3) doubled) ≡ 8) × (twice^ (free 2 (none 2)) ≡ 4)
too-many = refl , refl

-- With the label the regions are apart: a row of three bits has one owner.
one-owner : (b : Bool) (ρ : Bits 2) (p q : Followed 3 (b , ρ) (paths 3 1 (none 3) doubled)) → p ≡ q
one-owner b ρ p q = trans (snd (one-path 3 1 doubled (b , ρ)) p) (sym (snd (one-path 3 1 doubled (b , ρ)) q))

------------------------------------------------------------------------
-- 7. Two bits with one key

shared : Keys 2
shared _ = []

not-distinct : Distinct 2 shared → ⊥
not-distinct d = off (d x y refl)
  where
  off : x ≡ y → ⊥
  off ()
-- The search answers for the two rows in which the bits are equal, and the account for all.
shared-search : (search 2 [] (tree 2 shared eager-and) ≡ outcome (false ∷ true ∷ []) exhausted)
              × (reported (paths 2 2 (none 2) eager-and) ≡ outcome (false ∷ false ∷ false ∷ true ∷ []) exhausted)
shared-search = refl , refl
