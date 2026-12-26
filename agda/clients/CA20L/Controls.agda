{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20L, closed cases with results written by hand, and wrong ways to use one record.
module CA20L.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import CA20L.Loose

size : {A : Set} → List A → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

pass : {A : Set} → Decisions → A → A
pass _ b = b

record-of : {B : Set} → Nat → Decisions → Tree B → Priced B
record-of n δ u = gather pass n 0 [] δ u

serve : {B : Set} → Nat → Priced B → Outcome B
serve = select (λ _ b → b)

------------------------------------------------------------------------
-- 1. The generated query with bound 1. The second number is 1, 0 or 0, at the prices 2, 2 and 1.

prices : record-of 9 [] (second-number 1) ≡ priced ((2 , 1) ∷ (2 , 0) ∷ (1 , 0) ∷ []) 2
prices = refl

all-pairs : loose-pairs 1 3 [] ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []) exhausted
all-pairs = refl
-- One unit goes to the first number, and one is left for the second.
cut-pairs : loose-pairs 1 2 [] ≡ outcome ((1 , 0) ∷ (0 , 0) ∷ []) cut
cut-pairs = refl
as-searched : (loose-pairs 1 2 [] ≡ search 2 [] (tree independent 1)) × (loose-pairs 2 4 [] ≡ search 4 [] (tree independent 2))
as-searched = refl , refl

-- The fuel that a pair has left, and its decisions, the newest first
spare-of : {A : Set} → List (Trace A) → List Nat
spare-of []                 = []
spare-of (trace _ _ s ∷ xs) = s ∷ spare-of xs
spares : (spare-of (answers (pair-traces 5 [] (first-number 1) (second-number 1))) ≡ 2 ∷ 2 ∷ 3 ∷ 2 ∷ 2 ∷ 3 ∷ [])
       × (pair-traces 5 [] (first-number 1) (second-number 1) ≡ traced 5 [] (tree independent 1))
spares = refl , refl

------------------------------------------------------------------------
-- 2. A failed way that costs more than the fuel cuts the caller. The answer 5 costs one.

a b c : ID
a = false ∷ []
b = true ∷ []
c = []

fails-late : Tree Nat
fails-late = choice a (ret 5) (choice b fail fail)

failed-cut : (serve 1 (record-of 9 [] fails-late) ≡ outcome (5 ∷ []) cut) × (serve 2 (record-of 9 [] fails-late) ≡ outcome (5 ∷ []) exhausted)
failed-cut = refl , refl

-- Wrong: the greatest price of the answers
answers-only : {B : Set} → Priced B → Priced B
answers-only (priced rs _) = priced rs (dearest rs)
  where
  dearest : List (Nat × _) → Nat
  dearest []             = 0
  dearest ((p , _) ∷ rs) = larger p (dearest rs)
AnswersSay : Set
AnswersSay = (n m : Nat) (u : Tree Nat) → m ≤ n → serve m (answers-only (record-of n [] u)) ≡ search m [] u
failures-count : AnswersSay → ⊥
failures-count h with cong status (h 9 1 fails-late tt)
... | ()

------------------------------------------------------------------------
-- 3. Whose fuel

-- Wrong: every caller selects with the limit of the whole search.
whole-limit : {A B : Set} → Nat → Decisions → Tree A → Tree B → Outcome (A × B)
whole-limit n δ t u = walk (λ m own x → select (λ _ y → x , y) n (record-of n δ u)) n [] δ t
LimitIsEnough : Set
LimitIsEnough = (p n : Nat) → whole-limit n [] (first-number p) (second-number p) ≡ search n [] (tree independent p)
own-fuel : LimitIsEnough → ⊥
own-fuel h with cong status (h 1 2)
... | ()

-- Wrong: the spare fuel is what the record's own walk had left. The answers are right, and a later draw sees it.
record-spare : {A B : Set} → Nat → Decisions → Tree A → Tree B → Outcome (Trace (A × B))
record-spare n δ t u = walk (λ m own x → select (λ _ r → trace (x , snd (snd r)) (fst (snd r) ++ own) (fst r)) m (with-spare (gather (λ own y → own , y) n 0 [] δ u))) n [] δ t
  where
  open import Agda.Builtin.Nat using (_-_)
  with-spare : {X : Set} → Priced X → Priced (Nat × X)
  with-spare (priced rs g) = priced (go rs) g
    where
    go : List (Nat × _) → List (Nat × (Nat × _))
    go []             = []
    go ((p , x) ∷ rs) = (p , (n - p , x)) ∷ go rs
spare-differs : spare-of (answers (record-spare 5 [] (first-number 1) (second-number 1))) ≡ 3 ∷ 3 ∷ 4 ∷ 3 ∷ 3 ∷ 4 ∷ []
spare-differs = refl

-- A record is no good for a caller with more fuel than its limit. It would even say that nothing was left out.
beyond : (serve 1 (record-of 1 [] (second-number 1)) ≡ outcome (0 ∷ []) cut) × (serve 2 (record-of 1 [] (second-number 1)) ≡ outcome (0 ∷ []) exhausted)
       × (search 2 [] (second-number 1) ≡ outcome (1 ∷ 0 ∷ 0 ∷ []) exhausted)
beyond = refl , refl , refl

------------------------------------------------------------------------
-- 4. Decisions of the caller. The key `bound` is the first one of the second tree.

bound : ID
bound = top (second-number 1)
  where
  top : Tree Nat → ID
  top (choice i _ _) = i
  top _              = []

decided-before : (loose-pairs 1 2 ((bound , true) ∷ []) ≡ outcome ((1 , 0) ∷ (0 , 0) ∷ []) exhausted)
               × (search 2 ((bound , true) ∷ []) (tree independent 1) ≡ outcome ((1 , 0) ∷ (0 , 0) ∷ []) exhausted)
decided-before = refl , refl
-- A record that was made without the decision doesn't serve that caller.
made-before : serve 9 (record-of 9 [] (second-number 1)) ≡ outcome (1 ∷ 0 ∷ 0 ∷ []) exhausted
made-before = refl

------------------------------------------------------------------------
-- 5. The dependent triangle. Its second number reads the keys that the first one has decided.

triangle-excluded : (separate (same-first 1) (same-second 1) ≡ false) × (separate (first-number 2) (second-number 2) ≡ true)
triangle-excluded = refl , refl
triangle-right : checked 9 [] (same-first 1) (same-second 1) ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (0 , 0) ∷ []) exhausted
triangle-right = refl
-- The product would make up the pair (0, 1).
triangle-wrong : pairs 9 [] (same-first 1) (same-second 1) ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []) exhausted
triangle-wrong = refl
AlwaysProduct : Set
AlwaysProduct = (t u : Tree Nat) (n : Nat) → pairs n [] t u ≡ search n [] (pair t u)
keys-matter : AlwaysProduct → ⊥
keys-matter h with cong (λ o → size (answers o)) (h (same-first 1) (same-second 1) 9)
... | ()

------------------------------------------------------------------------
-- 6. Nothing is done for a first number that isn't reached. The second tree has 2^200 ways.

wide : Nat → ID → Tree Nat
wide zero    i = ret 0
wide (suc d) i = choice i (wide d (false ∷ i)) (wide d (true ∷ i))

not-reached : (pairs 0 [] (choice (true ∷ []) (ret 1) (ret 2)) (wide 200 []) ≡ outcome [] cut) × (pairs 9 [] (choice (true ∷ []) fail fail) (wide 200 []) ≡ outcome {Nat × Nat} [] exhausted)
not-reached = refl , refl
-- The record goes no further than the limit, and there it has no rows.
low-limit : pairs 1 [] (ret 3) (wide 200 []) ≡ outcome [] cut
low-limit = refl
