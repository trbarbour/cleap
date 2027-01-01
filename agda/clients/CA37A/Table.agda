{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A: `names?` from a table. The table has a row for each x up to b: is y = x wanted, y = x - 1, and
-- so on down to y = 0? `decide` reads nothing else. It gives the answers that `names?` gives, in their order,
-- or nothing where `names?` has a proof that there are none.
module CA37A.Table where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA34A.Asked using (Question; x-is; y-below-x; answer-to) renaming (Said to Answers)
open import CA35B.Depths
open import CA35B.Language
open import CA37A.Hidden
open import CA37A.Lists

Table : Set
Table = List (List Bool)

table : Condition → Nat → Table
table H b = upto b λ x → down-from x (H x)

------------------------------------------------------------------------
-- 1. What runs

any : List Bool → Bool
any row = not (none row)

lines : Table → List Line
lines = map λ row → any row , row

zip : {A B : Set} → List A → List B → List (A × B)
zip (x ∷ xs) (y ∷ ys) = (x , y) ∷ zip xs ys
zip _        _        = []

-- The answers to a list of questions, in front of others
sweep : List Question → List (Maybe Bool) → Answers → Answers
sweep (q ∷ qs) (nothing ∷ as)    l = sweep qs as l
sweep (q ∷ qs) (just false ∷ as) l = sweep qs as ((q , says-yes) ∷ l)
sweep (q ∷ qs) (just true ∷ as)  l = sweep qs as ((q , says-no) ∷ l)
sweep _        _                 l = l

-- Is a row right, if its x is kept or not?
row-right : List (Maybe Bool) → Bool × List Bool → Bool
row-right ay (k , row) = if-then k (agrees ay row) (none row)

if-right : Bool → Answers → Maybe Answers
if-right true  l = just l
if-right false l = nothing

-- Arguments, so that a compiled program makes each list once.
conclude : Nat → Table → (ax ay : List (Maybe Bool)) → Maybe Answers
conclude b T ax ay = if-right (all-of (row-right ay) (zip (turn (kept ax) []) T)) (sweep (first b λ k → x-is (b - k)) ax (sweep (first b y-below-x) ay []))

decide-lines : Nat → Table → List Line → Maybe Answers
decide-lines b T ls = conclude b T (one-proposal b (turn (map fst ls) [])) (proposal b ls)

decide : Nat → Table → Maybe Answers
decide b T = decide-lines b T (lines T)

------------------------------------------------------------------------
-- 2. It's what `names?` says.

private
  possible : Condition → Nat → Bool
  possible H x = not (every x λ y → not (H x y))

  best-x best-y : Condition → Nat → Nat → Maybe Bool
  best-x H b = propose b (_== b) λ _ k → possible H (b - k)
  best-y H b = propose b (possible H) λ x k → H x (x - k)

  zip-upto : {A B : Set} (f : Nat → A) (g : Nat → B) (n : Nat) → zip (upto n f) (upto n g) ≡ upto n (λ i → f i , g i)
  zip-upto f g zero    = refl
  zip-upto f g (suc n) = cong ((f 0 , g 0) ∷_) (zip-upto (later f) (later g) n)

  sweep-is : (q : Nat → Question) (f : Nat → Maybe Bool) (n : Nat) (l : Answers) → sweep (first n q) (first n f) l ≡ say q f n l
  sweep-is q f zero    l = refl
  sweep-is q f (suc n) l = trans at-front (trans (sweep-is (later q) (later f) n (say q f 1 l)) (sym (in-front n)))
    where
    at-front : sweep (first (suc n) q) (first (suc n) f) l ≡ sweep (first n (later q)) (first n (later f)) (say q f 1 l)
    at-front with f 0
    ... | nothing    = refl
    ... | just false = refl
    ... | just true  = refl
    step : (n : Nat) {l l′ : Answers} → say q f n l ≡ l′ → say q f (suc n) l ≡ say (λ _ → q n) (λ _ → f n) 1 l′
    step n refl = refl
    in-front : (n : Nat) → say q f (suc n) l ≡ say (later q) (later f) n (say q f 1 l)
    in-front zero    = refl
    in-front (suc n) = step (suc n) (in-front n)

module _ (H : Condition) (b : Nat) where

  private
    by-depth : table H b ≡ upto b (λ x → upto x λ k → H x (x - k))
    by-depth = upto≡ b λ x _ → down-is x (H x)

    any-is : (x : Nat) → any (down-from x (H x)) ≡ possible H x
    any-is x = cong not (trans (cong none (down-is x (H x))) (trans (none-upto _ x) (sym (every-turned x λ y → not (H x y)))))

    lines-are : lines (table H b) ≡ upto b (λ x → possible H x , upto x λ k → H x (x - k))
    lines-are = trans (map-upto _ _ b) (upto≡ b λ x _ → pair (any-is x) (down-is x (H x)))
      where
      pair : {A B : Set} {a a′ : A} {c c′ : B} → a ≡ a′ → c ≡ c′ → (a , c) ≡ (a′ , c′)
      pair refl refl = refl

    xs-are : one-proposal b (turn (map fst (lines (table H b))) []) ≡ first b (best-x H b)
    xs-are = trans (cong (one-proposal b) (trans (cong (λ ls → turn (map fst ls) []) lines-are) (trans (cong (λ l → turn l []) (map-upto fst _ b)) (turned b (possible H)))))
      (one-is b λ k → possible H (b - k))

    ys-are : proposal b (lines (table H b)) ≡ first b (best-y H b)
    ys-are = trans (cong (proposal b) lines-are) (proposal-is b (possible H) λ x k → H x (x - k))

    -- The test on the lists
    right : Bool
    right = all-of (row-right (first b (best-y H b))) (zip (turn (kept (first b (best-x H b))) []) (table H b))

    says : Nat → Nat → Bool
    says x y = keeps (about-x (best-list H b) b) b (b - x) && keeps (about-y (best-list H b)) x (x - y)

    right-is : right ≡ tested H b
    right-is = trans (cong (all-of (row-right (first b (best-y H b)))) zipped) (trans (all-upto _ _ b) (every≡ b λ x x≤ → trans (row x x≤ (keeps (best-x H b) b (b - x)) refl) (sym (turned-row x x≤))))
      where
      zipped : zip (turn (kept (first b (best-x H b))) []) (table H b) ≡ upto b (λ x → keeps (best-x H b) b (b - x) , upto x λ k → H x (x - k))
      zipped = trans (cong (λ l → zip l (table H b)) (trans (cong (λ l → turn l []) (kept-is b (best-x H b))) (turned b (keeps (best-x H b) b)))) (trans (cong (zip _) by-depth) (zip-upto _ _ b))
      row : (x : Nat) → x ≤ b → (a : Bool) → keeps (best-x H b) b (b - x) ≡ a
          → row-right (first b (best-y H b)) (a , upto x (λ k → H x (x - k))) ≡ every x (λ k → same? (a && keeps (best-y H b) x k) (H x (x - k)))
      row x x≤ true  _ = agrees-is b x (best-y H b) _ x≤
      row x x≤ false _ = none-upto _ x
      turned-row : (x : Nat) → x ≤ b → every x (λ y → same? (says x y) (H x y)) ≡ every x (λ k → same? (keeps (best-x H b) b (b - x) && keeps (best-y H b) x k) (H x (x - k)))
      turned-row x x≤ = trans (every-turned x _) (every≡ x λ k k≤ → cong (λ a → same? a (H x (x - k)))
        (trans (same-as-best H b x (x - k) x≤) (cong (λ i → keeps (best-x H b) b (b - x) && keeps (best-y H b) x i) (back x k k≤))))

  view : Named H b ⊎ No-names H b → Maybe Answers
  view (inl n) = just (list n)
  view (inr _) = nothing

  private
    settled-view : (a : Bool) (e : tested H b ≡ a) → view (settling H b a e) ≡ if-right a (best-list H b)
    settled-view true  e = refl
    settled-view false e = refl

    list-is : sweep (first b λ k → x-is (b - k)) (first b (best-x H b)) (sweep (first b y-below-x) (first b (best-y H b)) []) ≡ best-list H b
    list-is = trans (sweep-is _ (best-x H b) b _) (cong (say (λ k → x-is (b - k)) (best-x H b) b) (sweep-is y-below-x (best-y H b) b []))

  decide-is : decide b (table H b) ≡ view (names? H b)
  decide-is = trans (trans (cong (λ ax → conclude b (table H b) ax (proposal b (lines (table H b)))) xs-are) (cong (conclude b (table H b) (first b (best-x H b))) ys-are))
    (trans (cong (if-right right) list-is) (trans (cong (λ a → if-right a (best-list H b)) right-is) (sym (settled-view (tested H b) refl))))
