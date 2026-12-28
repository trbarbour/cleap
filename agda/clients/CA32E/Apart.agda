{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32E, two checked ways to see that two blocks show no tuple together, without a solve.
-- What a block fixes at a selected name is read off its conditions once. Two blocks are apart
--   * if they fix different bits at one position, or
--   * if a weighted sum of the bits lies in two intervals that don't touch.
-- A way comes with its proof, so the ledger can't be given anything else (Ready.agda). A test that
-- fails says nothing. In particular a condition on a name that isn't selected is not seen.

module CA32E.Apart where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (sym ; trans ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-mono ; +-zero ; choose)
open import CA13H.Language using (Val ; Var ; look ; _is_ ; _≐_ ; _≢_ ; Problem ; All)
open import CA21J.Tuples using (Selection ; picked)
open import CA27F.Exact using (Shows)
open import CA27F.Union using (Block ; block)
open import CA29D.Forest using (Family ; at)
open import CA30R.Ledger using (change)
open import CA30R.Right using (change-keeps)

-- `right` needs no solve: no tuple is shown by both.
record Way (j : Nat) : Set₁ where
  field
    Sight : Set                        -- what is worked out once for each block
    sight : Block j → Sight
    apart : Sight → Sight → Bool
    right : (a b : Block j) → apart (sight a) (sight b) ≡ true → (v : Val j) → Shows a v → Shows b v → ⊥
open Way public

------------------------------------------------------------------------
-- 1. What a block fixes

-- At each position the bit that all its tuples have there, if a condition says so
Marks : Nat → Set
Marks = Family (Maybe Bool)

unmarked : (w : Nat) → Marks w
unmarked zero    = tt
unmarked (suc w) = unmarked w , nothing

fixed : (w : Nat) → Problem w → Marks w
fixed w []              = unmarked w
fixed w ((x is b) ∷ ds) = change (λ _ → just b) (fixed w ds) x
fixed w ((_ ≐ _) ∷ ds)  = fixed w ds
fixed w ((_ ≢ _) ∷ ds)  = fixed w ds

selected-marks : {w : Nat} (j : Nat) → Selection w j → Marks w → Marks j
selected-marks zero    _       m = tt
selected-marks (suc j) (s , x) m = selected-marks j s m , at m x

marks : {j : Nat} → Block j → Marks j
marks {j} (block w s ds) = selected-marks j s (fixed w ds)

Fits : Maybe Bool → Bool → Set
Fits nothing  b = ⊤
Fits (just c) b = b ≡ c

Fit : {j : Nat} → Marks j → Val j → Set
Fit {zero}  _        _       = ⊤
Fit {suc j} (ms , m) (v , b) = Fit ms v × Fits m b

private
  unmarked-fits : (w : Nat) (θ : Val w) (x : Var w) → Fits (at (unmarked w) x) (look w θ x)
  unmarked-fits (suc w) (θ , b) (inl _) = tt
  unmarked-fits (suc w) (θ , b) (inr x) = unmarked-fits w θ x
  unmarked-fits zero    θ       ()

  fixed-fits : (w : Nat) (θ : Val w) (ds : Problem w) → All w θ ds → (x : Var w) → Fits (at (fixed w ds) x) (look w θ x)
  fixed-fits w θ []              _        = unmarked-fits w θ
  fixed-fits w θ ((x is b) ∷ ds) (e , es) = change-keeps (λ y m → Fits m (look w θ y)) (λ _ → just b) (fixed w ds) x (fixed-fits w θ ds es) e
  fixed-fits w θ ((_ ≐ _) ∷ ds)  (_ , es) = fixed-fits w θ ds es
  fixed-fits w θ ((_ ≢ _) ∷ ds)  (_ , es) = fixed-fits w θ ds es

  selected-fit : (w j : Nat) (s : Selection w j) (m : Marks w) (θ : Val w) → ((x : Var w) → Fits (at m x) (look w θ x)) → Fit (selected-marks j s m) (picked w j s θ)
  selected-fit w zero    s       m θ h = tt
  selected-fit w (suc j) (s , x) m θ h = selected-fit w j s m θ h , h x

-- Every tuple of a block has the bits that the marks name.
marks-fit : {j : Nat} (a : Block j) (v : Val j) → Shows a v → Fit (marks a) v
marks-fit {j} (block w s ds) v (θ , all , e) = subst (Fit (selected-marks j s (fixed w ds))) e (selected-fit w j s (fixed w ds) θ (fixed-fits w θ ds all))

------------------------------------------------------------------------
-- 2. Different bits at one position

differ : Maybe Bool → Maybe Bool → Bool
differ (just true)  (just false) = true
differ (just false) (just true)  = true
differ (just true)  (just true)  = false
differ (just false) (just false) = false
differ (just _)     nothing      = false
differ nothing      _            = false

conflict : {j : Nat} → Marks j → Marks j → Bool
conflict {zero}  _        _        = false
conflict {suc j} (ms , m) (ks , k) = choose (differ m k) true (conflict ms ks)

private
  no-bit : (m k : Maybe Bool) (b : Bool) → differ m k ≡ true → Fits m b → Fits k b → ⊥
  no-bit (just true)  (just false) b _ p q = clash (trans (sym p) q)
    where
    clash : true ≡ false → ⊥
    clash ()
  no-bit (just false) (just true)  b _ p q = clash (trans (sym p) q)
    where
    clash : false ≡ true → ⊥
    clash ()
  no-bit (just true)  (just true)  b ()
  no-bit (just false) (just false) b ()
  no-bit (just true)  nothing      b ()
  no-bit (just false) nothing      b ()
  no-bit nothing      _            b ()

  no-tuple : {j : Nat} (ms ks : Marks j) (v : Val j) → conflict ms ks ≡ true → Fit ms v → Fit ks v → ⊥
  no-tuple {zero}  _        _        _       ()
  no-tuple {suc j} (ms , m) (ks , k) (v , b) e (p , q) (r , s) = by (differ m k) refl e
    where
    by : (d : Bool) → differ m k ≡ d → choose d true (conflict ms ks) ≡ true → ⊥
    by true  d _ = no-bit m k b d q s
    by false _ e = no-tuple ms ks v e p r

by-position : {j : Nat} → Way j
by-position {j} = record
  { Sight = Marks j ; sight = marks ; apart = conflict
  ; right = λ a b e v p q → no-tuple (marks a) (marks b) v e (marks-fit a v p) (marks-fit b v q) }

------------------------------------------------------------------------
-- 3. Intervals of a weighted sum. The caller chooses the weights, and no choice is unsafe.

value : {j : Nat} → Family Nat j → Val j → Nat
value {zero}  _        _           = 0
value {suc j} (ws , w) (v , b) = choose b (value ws v + w) (value ws v)

-- The least and the greatest sum that the marks leave open
one-more : Nat → Maybe Bool → Nat × Nat → Nat × Nat
one-more w (just true)  (l , h) = l + w , h + w
one-more w (just false) (l , h) = l , h
one-more w nothing      (l , h) = l , h + w

interval : {j : Nat} → Family Nat j → Marks j → Nat × Nat
interval {zero}  _        _        = 0 , 0
interval {suc j} (ws , w) (ms , m) = one-more w m (interval ws ms)

-- They may not even touch.
separate : Nat × Nat → Nat × Nat → Bool
separate (l , h) (l′ , h′) = choose (h < l′) true (h′ < l)

private
  more : (a b w : Nat) → a ≤ b → a ≤ b + w
  more a b w p = subst (_≤ b + w) (+-zero a) (+-mono a b 0 w p tt)

  within-one : (w x : Nat) (m : Maybe Bool) (b : Bool) (i : Nat × Nat) → Fits m b → (fst i ≤ x) × (x ≤ snd i) →
               let y = choose b (x + w) x in (fst (one-more w m i) ≤ y) × (y ≤ snd (one-more w m i))
  within-one w x (just true)  true  (l , h) _ (p , q) = +-mono l x w w p (≤-refl w) , +-mono x h w w q (≤-refl w)
  within-one w x (just false) false (l , h) _ (p , q) = p , q
  within-one w x nothing      true  (l , h) _ (p , q) = more l x w p , +-mono x h w w q (≤-refl w)
  within-one w x nothing      false (l , h) _ (p , q) = p , more x h w q
  within-one w x (just true)  false _ () _
  within-one w x (just false) true  _ () _

  inside : {j : Nat} (ws : Family Nat j) (ms : Marks j) (v : Val j) → Fit ms v → (fst (interval ws ms) ≤ value ws v) × (value ws v ≤ snd (interval ws ms))
  inside {zero}  _        _        _           _       = tt , tt
  inside {suc j} (ws , w) (ms , m) (v , b) (p , q) = within-one w (value ws v) m b (interval ws ms) q (inside ws ms v p)

  below : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  below a       zero    ()
  below zero    (suc b) _ = tt
  below (suc a) (suc b) e = below a b e

  never : (a : Nat) → suc a ≤ a → ⊥
  never zero    ()
  never (suc a) p = never a p

  -- One interval ends before the other begins.
  gap : (x h l : Nat) → (h < l) ≡ true → x ≤ h → l ≤ x → ⊥
  gap x h l e p q = never h (≤-trans (suc h) l h (below h l e) (≤-trans l x h q p))

  separated : (i k : Nat × Nat) (x : Nat) → separate i k ≡ true → (fst i ≤ x) × (x ≤ snd i) → (fst k ≤ x) × (x ≤ snd k) → ⊥
  separated (l , h) (l′ , h′) x e (p , q) (r , s) = by (h < l′) refl e
    where
    by : (d : Bool) → (h < l′) ≡ d → choose d true (h′ < l) ≡ true → ⊥
    by true  d _ = gap x h l′ d q r
    by false _ e = gap x h′ l e s p

by-weight : {j : Nat} → Family Nat j → Way j
by-weight ws = record
  { Sight = Nat × Nat ; sight = λ a → interval ws (marks a) ; apart = separate
  ; right = λ a b e v p q → separated (interval ws (marks a)) (interval ws (marks b)) (value ws v) e (inside ws (marks a) v (marks-fit a v p)) (inside ws (marks b) v (marks-fit b v q)) }

------------------------------------------------------------------------
-- 4. With what the marks say, intervals never prove more than positions do, whatever the weights
-- are. They are only quicker to compare: two numbers in place of all positions.

private
  steps-over : (w : Nat) (m k : Maybe Bool) (i i′ : Nat × Nat) → differ m k ≡ false → fst i ≤ snd i′ → fst (one-more w m i) ≤ snd (one-more w k i′)
  steps-over w (just true)  (just true)  (l , _) (_ , h) _ p = +-mono l h w w p (≤-refl w)
  steps-over w (just true)  nothing      (l , _) (_ , h) _ p = +-mono l h w w p (≤-refl w)
  steps-over w (just false) (just false) (l , _) (_ , h) _ p = p
  steps-over w (just false) nothing      (l , _) (_ , h) _ p = more l h w p
  steps-over w nothing      (just true)  (l , _) (_ , h) _ p = more l h w p
  steps-over w nothing      (just false) (l , _) (_ , h) _ p = p
  steps-over w nothing      nothing      (l , _) (_ , h) _ p = more l h w p
  steps-over w (just true)  (just false) _ _ ()
  steps-over w (just false) (just true)  _ _ ()

  turned : (m k : Maybe Bool) → differ m k ≡ false → differ k m ≡ false
  turned (just true)  (just true)  _ = refl
  turned (just false) (just false) _ = refl
  turned (just true)  nothing      _ = refl
  turned (just false) nothing      _ = refl
  turned nothing      (just true)  _ = refl
  turned nothing      (just false) _ = refl
  turned nothing      nothing      _ = refl
  turned (just true)  (just false) ()
  turned (just false) (just true)  ()

  crossing : {j : Nat} (ws : Family Nat j) (ms ks : Marks j) → conflict ms ks ≡ false → (fst (interval ws ms) ≤ snd (interval ws ks)) × (fst (interval ws ks) ≤ snd (interval ws ms))
  crossing {zero}  _        _        _        _ = tt , tt
  crossing {suc j} (ws , w) (ms , m) (ks , k) e = by (differ m k) refl e
    where
    by : (d : Bool) → differ m k ≡ d → choose d true (conflict ms ks) ≡ false → (fst (interval (ws , w) (ms , m)) ≤ snd (interval (ws , w) (ks , k))) × (fst (interval (ws , w) (ks , k)) ≤ snd (interval (ws , w) (ms , m)))
    by true  _ ()
    by false d e = let p , q = crossing ws ms ks e in steps-over w m k (interval ws ms) (interval ws ks) d p , steps-over w k m (interval ws ks) (interval ws ms) (turned m k d) q

positions-enough : {j : Nat} (ws : Family Nat j) (ms ks : Marks j) → separate (interval ws ms) (interval ws ks) ≡ true → conflict ms ks ≡ true
positions-enough ws ms ks e = by (conflict ms ks) refl
  where
  by : (d : Bool) → conflict ms ks ≡ d → d ≡ true
  by true  _ = refl
  by false c = ⊥-elim (let p , q = crossing ws ms ks c in no (snd (interval ws ms) < fst (interval ws ks)) refl e p q)
    where
    no : (d : Bool) → (snd (interval ws ms) < fst (interval ws ks)) ≡ d → choose d true (snd (interval ws ks) < fst (interval ws ms)) ≡ true →
         fst (interval ws ms) ≤ snd (interval ws ks) → fst (interval ws ks) ≤ snd (interval ws ms) → ⊥
    no true  d _ p q = gap (snd (interval ws ms)) (snd (interval ws ms)) (fst (interval ws ks)) d (≤-refl (snd (interval ws ms))) q
    no false _ e p q = gap (snd (interval ws ks)) (snd (interval ws ks)) (fst (interval ws ms)) e (≤-refl (snd (interval ws ks))) p
