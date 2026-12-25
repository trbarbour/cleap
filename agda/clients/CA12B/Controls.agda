{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12B, closed trees with numbers written by hand, next to what the search of
-- Kics.Runtime reports, and what the prices of the successes can't tell.
module CA12B.Controls where

open import Kics.Base
open import Kics.Bag hiding (each)
open import Kics.Runtime
open import CA10E.Fuel using (need)
open import CA12B.Paths
open import CA12B.Greatest
open import CA12B.Threshold
open import CA12B.Diagnosis

a b c : ID
a = []
b = left []
c = right []

-- The three numbers of a tree: dearest success, deepest failure, whole tree.
numbers : Decisions → Tree Nat → Maybe Nat × (Maybe Nat × Nat)
numbers δ t = dearest-success δ t , deepest-failure δ t , need δ t

------------------------------------------------------------------------
-- The smallest example: a success beside two deeper failures

beside : Tree Nat
beside = choice a (ret 7) (choice b fail fail)

beside-numbers : numbers [] beside ≡ (just 1 , just 2 , 2)
beside-numbers = refl

beside-0 : search 0 [] beside ≡ outcome [] cut
beside-0 = refl
beside-1 : search 1 [] beside ≡ outcome (7 ∷ []) cut
beside-1 = refl
beside-2 : search 2 [] beside ≡ outcome (7 ∷ []) exhausted
beside-2 = refl

-- What each budget misses. At 1 it is no answer.
beside-shown : (shown (diagnose 0 [] beside) ≡ answer-lost 7 ((a , false) ∷ []))
             × (shown (diagnose 1 [] beside) ≡ failure-left ((b , true) ∷ (a , true) ∷ []))
             × (shown (diagnose 2 [] beside) ≡ all-done)
beside-shown = refl , refl , refl

-- So the list at 1 is complete, though the result is cut.
beside-complete : {v : Nat} → v ∈ answers (search 1 [] beside) ≅ Derivation [] beside v
beside-complete = paid-complete 1 [] beside tt

prices-fail : Finishing [] beside (by-prices [] beside) → ⊥
prices-fail f = finished f 1 tt

-- No use of the answers can mend this. The next tree gives the same list at every
-- budget and ends at 1, so the list doesn't determine the status.
short : Tree Nat
short = choice a (ret 7) fail

same-lists : (n : Nat) → answers (search n [] short) ≡ answers (search n [] beside)
same-lists zero          = refl
same-lists (suc zero)    = refl
same-lists (suc (suc n)) = refl

no-rule-for-the-list : (rule : Nat → List Nat → Status) → ((t : Tree Nat) (n : Nat) → rule n (answers (search n [] t)) ≡ status (search n [] t)) → ⊥
no-rule-for-the-list rule h = different (trans (sym (h short 1)) (h beside 1))
  where
  different : exhausted ≡ cut → ⊥
  different ()

------------------------------------------------------------------------
-- An expensive branch that can't be reached: its key is decided above it. The
-- height counts it, the paths don't have it.

expensive : Tree Nat
expensive = choice b (choice c fail (ret 9)) (choice c fail fail)

below : Tree Nat
below = choice a (choice a (ret 1) expensive) (ret 2)

below-numbers : (numbers [] below ≡ (just 1 , nothing , 1)) × (height below ≡ 4)
below-numbers = refl , refl

below-0 : search 0 [] below ≡ outcome [] cut
below-0 = refl
below-1 : search 1 [] below ≡ outcome (1 ∷ 2 ∷ []) exhausted
below-1 = refl

-- Decided before the search, nothing is fresh. With the other decision the branch
-- is reached, and costs what is new in it.
before : (numbers ((a , false) ∷ []) below ≡ (just 0 , nothing , 0))
       × (search 0 ((a , false) ∷ []) below ≡ outcome (1 ∷ []) exhausted)
before = refl , refl

expensive-numbers : (numbers ((a , true) ∷ []) expensive ≡ (just 2 , just 2 , 2))
                  × (numbers ((b , true) ∷ []) expensive ≡ (nothing , just 1 , 1))
expensive-numbers = refl , refl

-- The path to 1 meets two choices and decides one.
met-again : fresh [] below (inl tt) ≡ 1
met-again = refl

------------------------------------------------------------------------
-- Trees without a success

root : Tree Nat
root = fail

root-numbers : (numbers [] root ≡ (nothing , just 0 , 0)) × (search 0 [] root ≡ outcome [] exhausted)
root-numbers = refl , refl

root-finishing : Finishing [] root (by-prices [] root)
root-finishing = need-finishing [] root

barren : Tree Nat
barren = choice a (choice b fail fail) fail

barren-numbers : numbers [] barren ≡ (nothing , just 2 , 2)
barren-numbers = refl

barren-deepest : (asked [] barren (deepest [] barren) ≡ (b , true) ∷ (a , false) ∷ []) × (end [] barren (deepest [] barren) ≡ failed)
barren-deepest = refl , refl

barren-1 : search 1 [] barren ≡ outcome [] cut
barren-1 = refl
barren-2 : search 2 [] barren ≡ outcome [] exhausted
barren-2 = refl

-- Whatever number stands for "no success", it is wrong for one of these two trees.
no-convention : (k : Nat) → Finishing [] root k → Finishing [] barren k → ⊥
no-convention k p q = different (trans (sym (finishing-need [] root k p)) (finishing-need [] barren k q))
  where
  different : 0 ≡ 2 → ⊥
  different ()

-- Success and failure at one depth: the condition holds, and prices are enough.
even : Tree Nat
even = choice a (choice b (ret 3) fail) fail

even-finishing : Finishing [] even (by-prices [] even)
even-finishing = sufficient [] even (compared→within [] even tt)

------------------------------------------------------------------------
-- The gap has no bound: one success at price 1, and failures k deeper

-- All keys that are decided are shorter than `i`.
Shorter : Decisions → ID → Set
Shorter []            i = ⊤
Shorter ((j , _) ∷ δ) i = (suc (length j) ≤ length i) × Shorter δ i

private
  shorter-suc : (δ : Decisions) (i : ID) → Shorter δ i → Shorter δ (true ∷ i)
  shorter-suc []            i s       = tt
  shorter-suc ((j , _) ∷ δ) i (l , s) = ≤-suc (suc (length j)) (length i) l , shorter-suc δ i s

  other : (i j : ID) → suc (length j) ≤ length i → sameID i j ≡ false
  other (false ∷ i) []          l = refl
  other (true ∷ i)  []          l = refl
  other (false ∷ i) (false ∷ j) l = other i j l
  other (false ∷ i) (true ∷ j)  l = refl
  other (true ∷ i)  (false ∷ j) l = refl
  other (true ∷ i)  (true ∷ j)  l = other i j l

  undecided : (δ : Decisions) (i : ID) → Shorter δ i → decided i δ ≡ nothing
  undecided []            i s       = refl
  undecided ((j , _) ∷ δ) i (l , s) with sameID i j | other i j l
  ... | true  | ()
  ... | false | _ = undecided δ i s

failures : Nat → ID → Tree Nat
failures zero    i = fail
failures (suc k) i = choice i (failures k (true ∷ i)) (failures k (true ∷ i))

private
  max-same : (n : Nat) → max n n ≡ n
  max-same zero    = refl
  max-same (suc n) = cong suc (max-same n)

  most-failures : (want : End Nat → Bool) (k : Nat) (δ : Decisions) (i : ID) → Shorter δ i → (m : Maybe Nat)
                → m ≡ most want δ (failures k i) → (True (want failed) → m ≡ just k) × ((True (want failed) → ⊥) → m ≡ nothing)
  most-failures want zero δ i s m e with want failed
  ... | true  = (λ _ → e) , λ h → ⊥-elim (h tt)
  ... | false = (λ ()) , λ _ → e
  most-failures want (suc k) δ i s m e with decided i δ | undecided δ i s
  ... | just _  | ()
  ... | nothing | _ =
    (λ w → trans e (both-sides (fst (side false) w) (fst (side true) w))) , λ h → trans e (neither (snd (side false) h) (snd (side true) h))
    where
    side : (x : Bool) → _
    side x = most-failures want k ((i , x) ∷ δ) (true ∷ i) (≤-refl (length i) , shorter-suc δ i s) _ refl
    both-sides : {x y : Maybe Nat} → x ≡ just k → y ≡ just k → above x y ≡ just (suc k)
    both-sides refl refl = cong (λ n → just (suc n)) (max-same k)
    neither : {x y : Maybe Nat} → x ≡ nothing → y ≡ nothing → above x y ≡ nothing
    neither refl refl = refl

gap : Nat → Tree Nat
gap k = choice a (ret 7) (failures k (true ∷ a))

gap-by-prices : (k : Nat) → by-prices [] (gap k) ≡ 1
gap-by-prices k = cong (λ m → orZero (above (just 0) m)) (snd (most-failures succeeds k ((a , true) ∷ []) (true ∷ a) (tt , tt) _ refl) λ ())

gap-need : (k : Nat) → need [] (gap k) ≡ suc k
gap-need k = just-inj (trans (sym (most-need [] (gap k)))
  (cong (above (just 0)) (fst (most-failures any k ((a , true) ∷ []) (true ∷ a) (tt , tt) _ refl) tt)))
  where
  just-inj : {m n : Nat} → just m ≡ just n → m ≡ n
  just-inj e = cong (λ { (just m) → m ; nothing → zero }) e
