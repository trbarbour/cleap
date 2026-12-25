{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16D, part 4. "Is there a zero among the first n?" and then more of the same
-- source list. An answer comes in the ways in which the list yields, for some route to
-- yes, the join of what the route read and what the answer needs.
module CA16D.Source where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies
open import CA10E.Fuel using (searched)
open import CA10E.Budgets
open import CA11E.Price
open import Meaning.Demand using (Natᵖ; ⊥ᵖ; zeroᵖ; sucᵖ; wholeᴺ)
open import Link.Follow
open import CA13G.Source
open import CA13G.Same
open import CA13G.Observe
open import CA13G.Correspond
open import CA13G.Boundary
open import CA16D.State
open import CA16D.ReadOn
open import CA16D.Fuel

------------------------------------------------------------------------
-- One part, asked for. It is an observation, so what CA13G proves of those is there.

asking : Listᵖ → Observation ⊤
asking m = record { look = λ t → demandᴸ t m ; needs = λ _ → m ; equals = tts ; meets = λ _ _ _ → same-refl }

------------------------------------------------------------------------
-- Any question whose parts have no gaps, and any second reading

module Reading {A B : Set} (O : Observation A) (yes? : A → Bool) (P : Observation B) (front : (a : A) → Front (needs O a)) (e : Lst) where

  program : Tree (Maybe B)
  program = read-on O yes? P (listᴸ [] e)

  marks : (m : Listᵖ) → e ⇓ˡ m → Decisions
  marks m w = marksˡ [] e m w []

  -- The ways at the source: a route, and a way to the part that serves both.
  Ways-to : Maybe B → Set
  Ways-to = Routes O yes? P (e ⇓ˡ_) marks

  marked-as : (z : Maybe B) → Ways-to z → Decisions
  marked-as z (a , w) = marked O yes? P (e ⇓ˡ_) marks (part O yes? P a z) w

  cost-at : (j : Maybe Listᵖ) → Way O yes? P (e ⇓ˡ_) marks j → Nat
  cost-at nothing  ()
  cost-at (just m) w = costˡ e m w

  cost : (z : Maybe B) → Ways-to z → Nat
  cost z (a , w) = cost-at (part O yes? P a z) w

  private
    all : (z : Maybe B) → Reads [] (program , z) (Ways-to z) (marked-as z)
    all = by-routes O yes? P (e ⇓ˡ_) marks front (listᴸ [] e) [] λ m → part-reads [] e m [] λ _ _ → refl

    cost-size : (m : Listᵖ) (w : e ⇓ˡ m) → size (marks m w) ≡ costˡ e m w
    cost-size m w = trans (cong (λ w → size (marks m w)) (sym (to-from (source r) w))) (trans (cong size (sym (labels r d)))
      (trans (sized-whole (demandᴸ (listᴸ [] e) m) d) (trans (observed-price (asking m) [] e tt [] (λ _ _ → refl) d) (cong (costˡ e m) again))))
      where
      r = part-reads [] e m [] λ _ _ → refl
      d = from (source r) w
      again : to (source (observed (asking m) [] e tt [] λ _ _ → refl)) d ≡ w
      again = to-from (source r) w

  ways≅ : (z : Maybe B) → Derivation [] program z ≅ Ways-to z
  ways≅ z = source (all z)

  -- The same list of decisions, in the order in which they were made.
  decided-as : (z : Maybe B) (d : Derivation [] program z) → final [] program d ≡ marked-as z (to (ways≅ z) d)
  decided-as z = labels (all z)

  program-price : (z : Maybe B) (d : Derivation [] program z) → price [] program d ≡ cost z (to (ways≅ z) d)
  program-price z d = trans (sym (sized-whole program d)) (trans (cong size (decided-as z d)) (sizes (part O yes? P (fst (to (ways≅ z) d)) z) (snd (to (ways≅ z) d))))
    where
    sizes : (j : Maybe Listᵖ) (w : Way O yes? P (e ⇓ˡ_) marks j) → size (marked O yes? P (e ⇓ˡ_) marks j w) ≡ cost-at j w
    sizes nothing  ()
    sizes (just m) w = cost-size m w

  -- With fuel `f`, cut or not: exactly the ways that cost at most `f`, each at one position.
  returned : Provider Ways-to
  returned = renamed (searched [] program) ways≅

  returned-priced : Priced returned cost
  returned-priced = record
    { pays = λ f {z} x → subst (_≤ f) (program-price z _) (paid f [] program x)
    ; buys = λ f {z} w p → let x , h = bought f [] program (from (ways≅ z) w) (subst (_≤ f) (sym (there z w)) p) in
        x , trans (cong (to (ways≅ z)) h) (to-from (ways≅ z) w)
    }
    where
    there : (z : Maybe B) (w : Ways-to z) → price [] program (from (ways≅ z) w) ≡ cost z w
    there z w = trans (program-price z _) (cong (cost z) (to-from (ways≅ z) w))

  within-fuel : (f : Nat) (z : Maybe B) → z ∈ answers (search f [] program) ≅ Σ (Ways-to z) λ w → cost z w ≤ f
  within-fuel f z = admitted returned-priced f

  finished : (f : Nat) (z : Maybe B) → Exhausted (status (search f [] program)) → z ∈ answers (search f [] program) ≅ Ways-to z
  finished f z h = exact f [] program h ∘≅ ways≅ z

------------------------------------------------------------------------
-- The zero test

route-front : (n : Nat) (r : Route n) → Front (routeᵖ n r)
route-front zero    _          = tt
route-front (suc n) over       = tt
route-front (suc n) found      = (0 , refl) , tt
route-front (suc n) (past x r) = (suc x , refl) , route-front n r

-- On yes, `P` of the list that was searched. On no, nothing.
after-zero : {B : Set} → Nat → Observation B → Listᴸ → Tree (Maybe B)
after-zero n P = read-on (route-of n) (verdict n) P

-- It is the program one would write: the question as CA13G has it, and then the reading.
_ : {B : Set} (n : Nat) (P : Observation B) (t : Listᴸ) → after-zero n P t ≡ (zeroAmong n t >>=ᵀ resume (route-of n) (verdict n) P t)
_ = λ n P t → refl

module AfterZero {B : Set} (n : Nat) (P : Observation B) = Reading (route-of n) (verdict n) P (route-front n)

private
  hole-right : (p : Listᵖ) → p ⊔ˡ hole ≡ just p
  hole-right hole        = refl
  hole-right nilᵖ        = refl
  hole-right (consᵖ _ _) = refl

  one-cell : (a b : Natᵖ) (p m : Listᵖ) → ((c : Natᵖ) → a ⊔ⁿ b ≡ just c → c ≡ a) → both-parts consᵖ (a ⊔ⁿ b) (p ⊔ˡ hole) ≡ just m → m ≡ consᵖ a p
  one-cell a b p m f e = known (a ⊔ⁿ b) f (subst (λ j → both-parts consᵖ (a ⊔ⁿ b) j ≡ just m) (hole-right p) e)
    where
    known : (j : Maybe Natᵖ) → ((c : Natᵖ) → j ≡ just c → c ≡ a) → both-parts consᵖ j (just p) ≡ just m → m ≡ consᵖ a p
    known nothing  f e = ⊥-elim (nothing≢just e)
    known (just c) f e = trans (sym (cong (λ { nothing → m ; (just z) → z }) e)) (cong (λ c → consᵖ c p) (f c refl))

-- After a yes the first element is known: to ask for it reads nothing further.
first-known : (n : Nat) (r : Route n) (x : Maybe Nat) (m : Listᵖ) → verdict n r ≡ true → routeᵖ n r ⊔ˡ firstᵖ x ≡ just m → m ≡ routeᵖ n r
first-known zero    r          x        m v e = ⊥-elim (false≢true v)
first-known (suc n) over       x        m v e = ⊥-elim (false≢true v)
first-known (suc n) found      nothing  m v e = ⊥-elim (nothing≢just e)
first-known (suc n) (past y r) nothing  m v e = ⊥-elim (nothing≢just e)
first-known (suc n) found      (just x) m v e = one-cell zeroᵖ (wholeᴺ x) hole m (whole-join 0 (wholeᴺ x)) e
first-known (suc n) (past y r) (just x) m v e = one-cell (wholeᴺ (suc y)) (wholeᴺ x) (routeᵖ n r) m (whole-join (suc y) (wholeᴺ x)) e
