{-# OPTIONS --safe --cubical-compatible #-}

-- The controls of step CA9C, section 3. The expected lists are written by hand. Each
-- is compared with two computations: compatible pairs, and the search of the pair.
module CA9C.Cases where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Kics.Supplies using (_occurs-in_)
open import Link.Follow
open import Link.Read using (demand; tt-prop; any-order)
open import Meaning.Approximation using (Prop)
open import Meaning.Demand using (nat; _⊗_; ⊥ᵖ; pairᵖ; wholeᴺ)
open import Orders using (i; j; left-coin; right-coin; failure-first; coin-first)
open import CA9C.Partial
open import CA9C.Pairs
open import CA9C.Universal
open import CA9C.Bridge using (numbers; pair-demand; any-order-again)
open import CA9C.Observers using (all-answers; how-many; _∼[_]_; drop; set-score; either; either-comm; either-idem)

------------------------------------------------------------------------
-- Every occurrence of a tree with its report: one for each position in the answers
-- of the exact search, and the report is that of the derivation at this position.

module _ {A : Set} where
  positions : (vs : List A) → List (Σ A λ v → v ∈ vs)
  positions []       = []
  positions (x ∷ xs) = (x , inl refl) ∷ each (positions xs) λ { (v , m) → one (v , inr m) }

  reports : Tree A → List (A × Decisions)
  reports t = each (positions (all-answers t)) λ { (v , m) → one (v , final [] t (to (snd (runAll t)) m)) }

-- The compatible pairs of two lists of reports, with the union of each pair.
fitting : {A B : Set} → List (A × Decisions) → List (B × Decisions) → List ((A × B) × Decisions)
fitting xs ys = each xs λ { (a , δ) → each ys λ { (b , ε) → when (compatible? δ ε) ((a , b) , merge δ ε) } }
  where
  when : {A : Set} → Bool → A → List A
  when true  x = one x
  when false x = []

-- Reports are shown as what they say of `i` and of `j`.
L R - : Maybe Bool
L = just false
R = just true
- = nothing

shown : {A : Set} → List (A × Decisions) → List (A × (Maybe Bool × Maybe Bool))
shown xs = each xs λ { (a , δ) → one (a , decided i δ , decided j δ) }

both-ways : {A B : Set} → Tree A → Tree B → List ((A × B) × (Maybe Bool × Maybe Bool)) → Set
both-ways t u expected = (shown (fitting (reports t) (reports u)) ≡ expected) × (shown (reports (both-of t u)) ≡ expected)

number-pairs : {x y : Nat × Nat} → Prop (x ≡ y)
number-pairs = pair-prop numbers numbers

------------------------------------------------------------------------
-- 1. Two coins, each read to the end. Fresh ones give four pairs, and one coin used
-- twice gives the two on the diagonal.

coin-i coin-j : Tree Nat
coin-i = observeNat left-coin
coin-j = observeNat right-coin

fresh-four : both-ways coin-i coin-j
  ( ((0 , 0) , L , L) ∷ ((0 , 1) , L , R) ∷ ((1 , 0) , R , L) ∷ ((1 , 1) , R , R) ∷ [] )
fresh-four = refl , refl

shared-two : both-ways coin-i coin-i (((0 , 0) , L , -) ∷ ((1 , 1) , R , -) ∷ [])
shared-two = refl , refl

-- The same by the theorems, which count nothing.
fresh-product : Occ (both-of coin-i coin-j) ≅ Occ coin-i × Occ coin-j
fresh-product = product≅ numbers numbers coin-i coin-j λ
  { k (inl refl) (inl ()) ; k (inl _) (inr (inl ())) ; k (inl _) (inr (inr ())) ; k (inr (inl ())) ; k (inr (inr ())) }
shared-diagonal : Occ (both-of coin-i coin-i) ≅ Occ coin-i
shared-diagonal = diagonal≅ numbers coin-i

-- And as the pullback of two total reports: every occurrence of the coin decides `i`
-- and nothing else.
is-it : {A : Set} {x y : A} → x ∈ (y ∷ []) → x ≡ y
is-it (inl h) = sym h
is-it (inr ())

coin-full : (x : Occ coin-i) → Fills (i ∷ []) (report coin-i x)
coin-full (_ , inl _) = fills (λ { k (inl h) → false , subst (λ k → decided k ((i , false) ∷ []) ≡ just false) h refl ; k (inr ()) })
  λ k b e → inl (sym (cong fst (is-it (entry k ((i , false) ∷ []) e))))
coin-full (_ , inr _) = fills (λ { k (inl h) → true , subst (λ k → decided k ((i , true) ∷ []) ≡ just true) h refl ; k (inr ()) })
  λ k b e → inl (sym (cong fst (is-it (entry k ((i , true) ∷ []) e))))

module Shared = Total numbers numbers coin-i coin-i (i ∷ []) coin-full coin-full

shared-pullback : Occ (both-of coin-i coin-i) ≅ Σ (Occ coin-i) λ x → Σ (Occ coin-i) λ y → Shared.label x ≡ Shared.label′ y
shared-pullback = Shared.pullback≅

------------------------------------------------------------------------
-- 2. The second component isn't observed. Its coin is in no report and is no factor.

first-observed : both-ways coin-i (ret tt) (((0 , tt) , L , -) ∷ ((1 , tt) , R , -) ∷ [])
first-observed = refl , refl

-- On the lifted pair, with nothing demanded of the second component.
first-demanded : (n : Nat) → shown (reports (demand (nat ⊗ nat) (pairᴸ left-coin right-coin) (pairᵖ (wholeᴺ n) ⊥ᵖ)))
               ≡ shown (reports (demand nat left-coin (wholeᴺ n) >>=ᵀ λ _ → ret tt))
first-demanded n = refl
_ : shown (reports (demand (nat ⊗ nat) (pairᴸ left-coin right-coin) (pairᵖ (wholeᴺ 1) ⊥ᵖ))) ≡ (tt , R , -) ∷ []
_ = refl

------------------------------------------------------------------------
-- 3. Nothing decided, and one decision, on the same potential domain

-- They fit, though the reports differ.
nothing-and-left : both-ways (ret tt) (demand nat left-coin (wholeᴺ 0)) (((tt , tt) , L , -) ∷ [])
nothing-and-left = refl , refl

-- What two wrong rules would give: equal reports, and completing what is open.
equal-reports : {A B : Set} → List (A × Decisions) → List (B × Decisions) → List (A × B)
equal-reports xs ys = each xs λ { (a , δ) → each ys λ { (b , ε) → keep (tables (table (i ∷ []) δ) (table (i ∷ []) ε)) (a , b) } }

completed : {A : Set} → List (A × Decisions) → List (A × Bool)
completed xs = each xs λ { (a , δ) → each (false ∷ true ∷ []) λ b → when (compatible? δ ((i , b) ∷ [])) (a , b) }
  where
  when : {A : Set} → Bool → A → List A
  when true  x = one x
  when false x = []

left-read : List (⊤ × Decisions)
left-read = reports (demand nat left-coin (wholeᴺ 0))

_ : equal-reports (reports (ret tt)) left-read ≡ []
_ = refl

-- With both open there is one pair. Completions of `i` make it two.
nothing-twice : both-ways (ret tt) (ret tt) (((tt , tt) , - , -) ∷ [])
nothing-twice = refl , refl
_ : completed (fitting (reports (ret tt)) (reports (ret tt))) ≡ ((tt , tt) , false) ∷ ((tt , tt) , true) ∷ []
_ = refl

------------------------------------------------------------------------
-- 4. Opposite alternatives of one choice

opposite : both-ways (demand nat left-coin (wholeᴺ 0)) (demand nat left-coin (wholeᴺ 1)) []
opposite = refl , refl

no-opposite : Pairs [] (demand nat left-coin (wholeᴺ 0)) tt (demand nat left-coin (wholeᴺ 1)) tt → ⊥
no-opposite p = from (snd (runAll (demand nat left-coin (wholeᴺ 0) >>=ᵀ λ _ → demand nat left-coin (wholeᴺ 1))))
  (from (pair-demand left-coin left-coin (wholeᴺ 0) (wholeᴺ 1) []) p)

------------------------------------------------------------------------
-- 5. Two choices that both give zero

two-zeros : Tree Nat
two-zeros = observeNat (choiceᴺ i zeroᴸ zeroᴸ)

two-occurrences : shown (reports two-zeros) ≡ (0 , L , -) ∷ (0 , R , -) ∷ []
two-occurrences = refl

one-value : all-answers two-zeros ∼[ true ] (0 ∷ [])
one-value = drop tt

-- To exchange the two is a correspondence that keeps every value. No client that
-- looks only at values can object.
exchanged : (v : Nat) → Derivation [] two-zeros v ≅ Derivation [] two-zeros v
exchanged v = iso over over (λ { (inl _) → refl ; (inr _) → refl }) (λ { (inl _) → refl ; (inr _) → refl })
  where
  over : Derivation [] two-zeros v → Derivation [] two-zeros v
  over (inl e) = inr e
  over (inr e) = inl e

-- A client that looks at the branch of `i` can.
branch : Occ two-zeros → Maybe Bool
branch x = decided i (report two-zeros x)

not-kept : ((d : Derivation [] two-zeros 0) → branch (0 , to (exchanged 0) d) ≡ branch (0 , d)) → ⊥
not-kept f = false≢true (sym (just-injective (f (inl refl))))

------------------------------------------------------------------------
-- 6. Failure and a coin, in the two orders of Orders.agda

-- As occurrences they are the same, by the comparison: there are none.
no-pairs : Corresponds [] failure-first tt coin-first tt
no-pairs = any-order-again nat nat failᴺ left-coin (wholeᴺ 0) (wholeᴺ 0) []
_ : (reports failure-first ≡ []) × (reports coin-first ≡ [])
_ = refl , refl

-- At zero fuel both lists are empty, and only the first search is finished.
same-list : answers (search 0 [] failure-first) ≡ answers (search 0 [] coin-first)
same-list = refl
other-status : (status (search 0 [] failure-first) ≡ exhausted) × (status (search 0 [] coin-first) ≡ cut)
other-status = refl , refl

-- So the status is no function of the pairs that fit, in any type of reports.
no-status-from-pairs : (s : List ((⊤ × ⊤) × Decisions) → Status)
  → s (fitting (reports (demand nat failᴺ (wholeᴺ 0))) (reports (demand nat left-coin (wholeᴺ 0)))) ≡ status (search 0 [] failure-first)
  → s (fitting (reports (demand nat left-coin (wholeᴺ 0))) (reports (demand nat failᴺ (wholeᴺ 0)))) ≡ status (search 0 [] coin-first) → ⊥
no-status-from-pairs s a b = subst Exhausted (trans (sym a) b) tt

------------------------------------------------------------------------
-- 7. Failure in a component that nobody asks for

not-strict : both-ways coin-i (demand nat failᴺ ⊥ᵖ) (((0 , tt) , L , -) ∷ ((1 , tt) , R , -) ∷ [])
not-strict = refl , refl

asked-and-failed : both-ways coin-i (observeNat failᴺ) []
asked-and-failed = refl , refl

beside-failure : (n : Nat) → Derivation [] (demand (nat ⊗ nat) (pairᴸ left-coin failᴺ) (pairᵖ (wholeᴺ n) ⊥ᵖ)) tt
               ≅ Derivation [] (demand nat left-coin (wholeᴺ n)) tt
beside-failure n = pair-demand left-coin failᴺ (wholeᴺ n) ⊥ᵖ [] ∘≅ iso fst alone
  (λ { (d , e , c) → again d e c }) (λ _ → refl)
  where
  t = demand nat left-coin (wholeᴺ n)
  alone : Derivation [] t tt → Pairs [] t tt (demand nat failᴺ ⊥ᵖ) tt
  alone d = d , refl , is-compatible (final [] t d) [] (λ k b c e f → ⊥-elim (nothing≢just f))
  again : (d : Derivation [] t tt) (e : tt ≡ tt) (c : Compatible (final [] t d) (final [] (demand nat failᴺ ⊥ᵖ) e)) → alone d ≡ (d , e , c)
  again d e c = same (tt-prop refl e) c
    where
    same : {e : tt ≡ tt} → refl ≡ e → (c : Compatible (final [] t d) []) → _≡_ {A = Pairs [] t tt (demand nat failᴺ ⊥ᵖ) tt} (alone d) (d , e , c)
    same refl c = cong (λ c → d , refl , c) (compatible-prop (final [] t d) [] _ c)

------------------------------------------------------------------------
-- 8. No pullback in general. Two lifted numbers that may leave `i` open. Whatever
-- type of labels is chosen, and whatever each side reports in it, equality of labels
-- isn't which occurrences fit.

k : ID
k = true ∷ true ∷ []

maybe-left maybe-right : Tree Nat
maybe-left  = observeNat (choiceᴺ j zeroᴸ (choiceᴺ i (sucᴸ zeroᴸ) failᴺ))
maybe-right = observeNat (choiceᴺ k zeroᴸ (choiceᴺ i failᴺ (sucᴸ zeroᴸ)))

three-fit : both-ways maybe-left maybe-right (((0 , 0) , - , L) ∷ ((0 , 1) , R , L) ∷ ((1 , 0) , L , R) ∷ [])
three-fit = refl , refl

private
  Fits : Occ maybe-left → Occ maybe-right → Set
  Fits = Fit numbers numbers maybe-left maybe-right

no-common-label : {D : Set} (f : Occ maybe-left → D) (g : Occ maybe-right → D)
  → ((x : Occ maybe-left) (y : Occ maybe-right) → Fits x y → f x ≡ g y)
  → ((x : Occ maybe-left) (y : Occ maybe-right) → f x ≡ g y → Fits x y) → ⊥
no-common-label f g there back = back went-left went-right
  (trans (there went-left open-right tt) (trans (sym (there open-left open-right tt)) (there open-left went-right tt)))
  where
  open-left went-left : Occ maybe-left
  open-left = 0 , inl refl
  went-left = 1 , inr (inl refl)
  open-right went-right : Occ maybe-right
  open-right = 0 , inl refl
  went-right = 1 , inr (inr refl)
