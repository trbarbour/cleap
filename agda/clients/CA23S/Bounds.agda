{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23S: when 2^j is the size of the attainable universe, and when it is too large. A
-- repeated coordinate and a preset bit each make it too large. Coordinates that are all
-- different, without conditions, reach it. A coordinate that the others determine adds nothing.
module CA23S.Bounds where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Var ; Val ; look ; Problem)
open import CA13H.Brute using (passes-all ; flip)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (Once ; size ; inl≢inr ; inr-same)
open import CA15D.Rows using (map)
open import CA21J.Tuples using (Selection ; picked)
open import CA21J.Exact using (no-repeat)
open import CA23S.Lists
open import CA23S.Universe
open import CA23S.Exact using (Attainable ; universe-exact ; loose ; tight)

------------------------------------------------------------------------
-- The coordinates of a selection

coordinate : (w j : Nat) → Selection w j → Var j → Var w
coordinate w (suc j) (s , x) (inl _) = x
coordinate w (suc j) (s , x) (inr i) = coordinate w j s i

look-picked : (w j : Nat) (s : Selection w j) (θ : Val w) (i : Var j) → look j (picked w j s θ) i ≡ look w θ (coordinate w j s i)
look-picked w (suc j) (s , x) θ (inl _) = refl
look-picked w (suc j) (s , x) θ (inr i) = look-picked w j s θ i

private
  -- A row from its bits
  row : (n : Nat) → (Var n → Bool) → Val n
  row zero    f = tt
  row (suc n) f = row n (λ x → f (inr x)) , f (inl tt)

  look-row : (n : Nat) (f : Var n → Bool) (x : Var n) → look n (row n f) x ≡ f x
  look-row (suc n) f (inl tt) = refl
  look-row (suc n) f (inr x)  = look-row n (λ x → f (inr x)) x

  same-row : (n : Nat) (θ ω : Val n) → ((x : Var n) → look n θ x ≡ look n ω x) → θ ≡ ω
  same-row zero    θ       ω       h = refl
  same-row (suc n) (θ , a) (ω , b) h = pair (same-row n θ ω λ x → h (inr x)) (h (inl tt))
    where
    pair : {θ ω : Val n} {a b : Bool} → θ ≡ ω → a ≡ b → _≡_ {A = Val (suc n)} (θ , a) (ω , b)
    pair refl refl = refl

  is : (n : Nat) → Var n → Var n → Bool
  is (suc n) (inl _) (inl _) = true
  is (suc n) (inl _) (inr _) = false
  is (suc n) (inr _) (inl _) = false
  is (suc n) (inr x) (inr y) = is n x y

  is-self : (n : Nat) (x : Var n) → is n x x ≡ true
  is-self (suc n) (inl _) = refl
  is-self (suc n) (inr x) = is-self n x

  is-other : (n : Nat) (x y : Var n) → (x ≡ y → ⊥) → is n x y ≡ false
  is-other (suc n) (inl tt) (inl tt) h = ⊥-elim (h refl)
  is-other (suc n) (inl _)  (inr _)  h = refl
  is-other (suc n) (inr _)  (inl _)  h = refl
  is-other (suc n) (inr x)  (inr y)  h = is-other n x y λ e → h (cong inr e)

  true≢false : true ≡ false → ⊥
  true≢false ()

  flip-other : (b : Bool) → flip b ≡ b → ⊥
  flip-other true  ()
  flip-other false ()

------------------------------------------------------------------------
-- Too large

module _ (n k j : Nat) (s : Selection (k + n) j) (cs : Problem k) where

  private
    w = k + n
    all = universe n k j s cs

  -- One name at two coordinates: the string with different bits there can't occur.
  repeated : (i l : Var j) → (i ≡ l → ⊥) → coordinate w j s i ≡ coordinate w j s l → suc (size all) ≤ twice^ j
  repeated i l i≢l e = loose n k j s cs odd λ { (θ , _ , p) → true≢false
    (trans (sym (trans (look-row j (is j i) i) (is-self j i))) (trans (cong (λ v → look j v i) (sym p)) (trans (look-picked w j s θ i) (trans (cong (look w θ) e)
      (trans (sym (look-picked w j s θ l)) (trans (cong (λ v → look j v l) p) (trans (look-row j (is j i) l) (is-other j i l i≢l)))))))) }
    where
    odd : Val j
    odd = row j (is j i)

  -- A bit that the caller's conditions fix
  preset : (i : Var j) (b : Bool) → ((θ : Val w) → passes-all w (of-all n k cs) θ ≡ true → look w θ (coordinate w j s i) ≡ b) → suc (size all) ≤ twice^ j
  preset i b h = loose n k j s cs (row j λ _ → flip b) λ { (θ , q , p) → flip-other b
    (trans (sym (look-row j (λ _ → flip b) i)) (trans (cong (λ v → look j v i) (sym p)) (trans (look-picked w j s θ i) (h θ q)))) }

------------------------------------------------------------------------
-- Reached

module _ (n k j : Nat) (s : Selection (k + n) j) where

  different : ((i l : Var j) → coordinate (k + n) j s i ≡ coordinate (k + n) j s l → i ≡ l) → size (universe n k j s []) ≡ twice^ j
  different h = tight n k j s [] λ v → row w (given j s v) , refl , same-row j _ v λ i → trans (look-picked w j s (row w (given j s v)) i) (trans (look-row w (given j s v) (coordinate w j s i)) (found j s h v i))
    where
    w = k + n
    or-else : Bool → Bool → Bool → Bool
    or-else true  b c = b
    or-else false b c = c
    -- The bit that the string asks of a name, and `false` for the names that aren't selected
    given : (j : Nat) → Selection w j → Val j → Var w → Bool
    given zero    s       v       y = false
    given (suc j) (s , x) (v , b) y = or-else (is w x y) b (given j s v y)
    found : (j : Nat) (s : Selection w j) → ((i l : Var j) → coordinate w j s i ≡ coordinate w j s l → i ≡ l) → (v : Val j) (i : Var j) → given j s v (coordinate w j s i) ≡ look j v i
    found (suc j) (s , x) h (v , b) (inl _) = cong (λ c → or-else c b (given j s v x)) (is-self w x)
    found (suc j) (s , x) h (v , b) (inr i) = trans (cong (λ c → or-else c b (given j s v (coordinate w j s i))) (is-other w x (coordinate w j s i) λ e → inl≢inr (h (inl tt) (inr i) e)))
      (found j s (λ i l e → inr-same (h (inr i) (inr l) e)) v i)

------------------------------------------------------------------------
-- A last coordinate that the others determine, by any rule: a repetition, an equality of the
-- caller, a preset bit. The universe then has the size that it has without it.

module _ (n k j : Nat) (s : Selection (k + n) j) (x : Var (k + n)) (cs : Problem k) (rule : Val j → Bool) where

  private
    w = k + n
    more = universe n k (suc j) (s , x) cs
    less = universe n k j s cs

    size-map : {A B : Set} (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
    size-map g []       = refl
    size-map g (_ ∷ xs) = cong suc (size-map g xs)

    to-map : {A B : Set} (g : A → B) (xs : List A) {x : A} → x ∈ xs → g x ∈ map g xs
    to-map g (x ∷ xs) (inl e) = inl (cong g e)
    to-map g (x ∷ xs) (inr m) = inr (to-map g xs m)

    once : (j : Nat) (s : Selection w j) → Once (universe n k j s cs)
    once j s = no-repeat w 0 [] j s (of-all n k cs) (free w ∷ [])

  determined : ((θ : Val w) → passes-all w (of-all n k cs) θ ≡ true → look w θ x ≡ rule (picked w j s θ)) → size more ≡ size less
  determined h = both-ways (size more) (size less)
    (subst (size more ≤_) (size-map with-rule less) (no-longer more (map with-rule less) (once (suc j) (s , x)) λ v m → ahead v (fst (universe-exact n k (suc j) (s , x) cs v) m)))
    (subst (size less ≤_) (size-map fst more) (no-longer less (map fst more) (once j s) λ v m → back v (fst (universe-exact n k j s cs v) m)))
    where
    with-rule : Val j → Val (suc j)
    with-rule v = v , rule v
    ahead : (v : Val (suc j)) → Attainable n k (suc j) (s , x) cs v → v ∈ map with-rule less
    ahead _ (θ , q , refl) = subst (λ b → (picked w j s θ , b) ∈ map with-rule less) (sym (h θ q)) (to-map with-rule less (snd (universe-exact n k j s cs (picked w j s θ)) (θ , q , refl)))
    back : (v : Val j) → Attainable n k j s cs v → v ∈ map fst more
    back _ (θ , q , refl) = to-map fst more (snd (universe-exact n k (suc j) (s , x) cs (picked w (suc j) (s , x) θ)) (θ , q , refl))
