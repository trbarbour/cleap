{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11D: the certificate that is carried to another store, and what its reader is.
-- That reader is INDUCED: it goes back to the reference search along `one-outcome` and
-- reads there. CA11D.Operational has the other kind.
module CA11D.Store where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Correct using (value-eq)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import CA10A.Answers
open import CA10J.Linked
open import CA10J.RightFirst using (leftward; left-first)
open import CA10J.Searches
open import CA10J.Agreement using (one-outcome; answers-by)
open import CA11D.Maps
open import CA11D.Square

-- A position in one outcome as a position in an equal one, with the same number.
reindex : {A : Set} {r s : Outcome A} → r ≡ s → {v : A} → v ∈ answers r → v ∈ answers s
reindex p {v} = subst (λ r → v ∈ answers r) p

-- A certificate carried along an equation of outcomes reads a position where the
-- original reads the position that it came from.
carried-reads : {τ : Ty} {e : Exp ∅ τ} {r s : Outcome (Val τ)} (p : r ≡ s) (b : Answers {τ} e s) {v : Val τ} (m : v ∈ answers r)
              → founded (subst (Answers {τ} e) (sym p) b) m ≡ founded b (reindex p m)
carried-reads refl b m = refl

reindex-back : {A : Set} {r s : Outcome A} (p : r ≡ s) {v : A} (m : v ∈ answers s) → reindex p (reindex (sym p) m) ≡ m
reindex-back refl m = refl

module _ (s : Store) (j : Join) (p : Linked) (n : Nat) where

  same : searchBy s j n (shape p) ≡ leftward p n
  same = one-outcome s j n (shape p)

  answers-by-reads : {v : Val (ty p)} (m : v ∈ answers (searchBy s j n (shape p)))
                   → founded (answers-by s j p n) m ≡ founded (left-first p n) (reindex same m)
  answers-by-reads = carried-reads same (left-first p n)

  to-reference : answers-by s j p n ⇒ left-first p n
  to-reference = keeping (reindex same) (λ m → sym (answers-by-reads m))

  from-reference : left-first p n ⇒ answers-by s j p n
  from-reference = keeping (reindex (sym same)) λ m →
    trans (answers-by-reads (reindex (sym same) m)) (cong (founded (left-first p n)) (reindex-back same m))

-- Stores, joins and budgets at once, at cuts too.
change : (s s′ : Store) (j j′ : Join) (p : Linked) (n m : Nat) → n ≤ m → answers-by s j p n ⇒ answers-by s′ j′ p m
change s s′ j j′ p n m q = to-reference s j p n then grow-left p n m q then from-reference s′ j′ p m

------------------------------------------------------------------------
-- The certificate and the map above use the SAME proof of the equation. Another proof
-- gives the same map too, since values can be compared, and so can outcomes. That is
-- proved here for these types by CA8's `unique` (Hedberg), and isn't assumed of others.

private
  list-eq : {A : Set} → Discrete A → Discrete (List A)
  list-eq _==_ []       []       = yes refl
  list-eq _==_ []       (_ ∷ _)  = no λ ()
  list-eq _==_ (_ ∷ _)  []       = no λ ()
  list-eq _==_ (x ∷ xs) (y ∷ ys) with x == y | list-eq _==_ xs ys
  ... | yes refl | yes refl = yes refl
  ... | no f     | _        = no λ e → f (heads e)
    where
    heads : (x ∷ xs) ≡ (y ∷ ys) → x ≡ y
    heads e = cong (λ { [] → x ; (z ∷ _) → z }) e
  ... | yes _    | no f     = no λ e → f (cong (λ { [] → [] ; (_ ∷ zs) → zs }) e)

  status-eq : Discrete Status
  status-eq exhausted exhausted = yes refl
  status-eq exhausted cut       = no λ ()
  status-eq cut       exhausted = no λ ()
  status-eq cut       cut       = yes refl

outcome-eq : {A : Set} → Discrete A → Discrete (Outcome A)
outcome-eq _==_ (outcome xs p) (outcome ys q) with list-eq _==_ xs ys | status-eq p q
... | yes refl | yes refl = yes refl
... | no f     | _        = no λ e → f (cong answers e)
... | yes _    | no f     = no λ e → f (cong status e)

any-equation : {τ : Ty} {r s : Outcome (Val τ)} (p q : r ≡ s) {v : Val τ} (m : v ∈ answers r) → reindex p m ≡ reindex q m
any-equation {τ} p q m = cong (λ e → reindex e m) (unique (outcome-eq (value-eq τ)) p q)
