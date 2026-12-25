{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16D, part 5. What must survive the yes, and what goes wrong without it. For
-- each occurrence of the yes that is: the decisions that IT made, and its spare fuel.
-- A client that keeps the yes alone and starts again returns the right answers and
-- also the MIXED ones, which take the list in two ways that no evaluation has at once.
module CA16D.Restart where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies
open import Link.Follow
open import CA9C.Partial
open import CA9C.Pairs using (both-of)
open import CA10G.Sequence using (then≅; dependent≅)
open import CA13G.Source
open import CA13G.Same
open import CA13G.Observe
open import CA13G.Correspond
open import CA13G.Twice using (fresh≅)
open import CA13G.Boundary using (forgetting)
open import CA13I.Replay using (Trace; traced; replay; replayed)
open import CA16D.ReadOn
open import CA16D.Source using (asking)

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. What is enough

-- The question alone is searched, and each yes or no is kept with what it decided and
-- what fuel it left. From these the reading goes on as if it had never stopped: the
-- same answers in the same order, and the same status, at every fuel. The route isn't
-- needed for it.
goes-on-as-one : (O : Observation A) (yes? : A → Bool) (P : Observation B) (n : Nat) (δ : Decisions) (t u : Listᴸ)
               → search n δ (asked-then O yes? P t u) ≡ replay δ (resume O yes? P u) (traced n δ (mapᵀ yes? (look O t)))
goes-on-as-one O yes? P n δ t u = replayed n (mapᵀ yes? (look O t)) (resume O yes? P u) δ

------------------------------------------------------------------------
-- 2. Starting again

-- Search the first, keep its answers alone, and search what follows each from `δ`. All
-- fuel is given, so that nothing below comes from a cut.
restart : Decisions → Tree A → (A → Tree B) → List B
restart δ t k = each (answers (search (height t) δ t)) λ a → answers (search (height (k a)) δ (k a))

-- Its answers are any derivation of the first with any derivation of the second,
Unlinked : Decisions → Tree A → (A → Tree B) → B → Set
Unlinked {A} δ t k z = Σ A λ a → Derivation δ t a × Derivation δ (k a) z

restarted≅ : (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} → z ∈ restart δ t k ≅ Unlinked δ t k z
restarted≅ δ t k = ∈-each (answers (search (height t) δ t)) _ ∘≅ Σ≅ λ a → ×≅ (whole t) (whole (k a))
  where
  whole : {C : Set} {v : C} (t : Tree C) → v ∈ answers (search (height t) δ t) ≅ Derivation δ t v
  whole t = exact (height t) δ t (exhausts (height t) δ t (≤-refl (height t)))

not : Bool → Bool
not true  = false
not false = true

-- and those are the answers of the program itself, and one more for each pair that
-- decided some choice in opposite ways.
Mixed : Decisions → Tree A → (A → Tree B) → B → Set
Mixed {A} δ t k z = Σ A λ a → Σ (Derivation δ t a) λ d → Σ (Derivation δ (k a) z) λ e → True (not (compatible? (final δ t d) (final δ (k a) e)))

restart-splits : (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} → Unlinked δ t k z ≅ Derivation δ (t >>=ᵀ k) z ⊎ Mixed δ t k z
restart-splits {A} δ t k {z} = halve ∘≅ (flipped (dependent≅ δ t k) ⊎≅ id≅)
  where
  by : (b : Bool) → True b ⊎ True (not b)
  by true  = inl tt
  by false = inr tt
  by-yes : (b : Bool) (c : True b) → by b ≡ inl c
  by-yes true c = refl
  by-no : (b : Bool) (c : True (not b)) → by b ≡ inr c
  by-no false c = refl
  test : (a : A) → Derivation δ t a → Derivation δ (k a) z → Bool
  test a d e = compatible? (final δ t d) (final δ (k a) e)
  Halves : Set
  Halves = (Σ A λ a → Σ (Derivation δ t a) λ d → Σ (Derivation δ (k a) z) λ e → True (test a d e)) ⊎ Mixed δ t k z
  put : (a : A) (d : Derivation δ t a) (e : Derivation δ (k a) z) → True (test a d e) ⊎ True (not (test a d e)) → Halves
  put a d e (inl c) = inl (a , d , e , c)
  put a d e (inr c) = inr (a , d , e , c)
  back : Halves → Unlinked δ t k z
  back (inl (a , d , e , _)) = a , d , e
  back (inr (a , d , e , _)) = a , d , e
  round : (a : A) (d : Derivation δ t a) (e : Derivation δ (k a) z) (x : True (test a d e) ⊎ True (not (test a d e))) → back (put a d e x) ≡ (a , d , e)
  round a d e (inl _) = refl
  round a d e (inr _) = refl
  halve : Unlinked δ t k z ≅ Halves
  halve = iso (λ { (a , d , e) → put a d e (by (test a d e)) }) back (λ { (a , d , e) → round a d e (by (test a d e)) })
    (λ { (inl (a , d , e , c)) → cong (put a d e) (by-yes (test a d e) c) ; (inr (a , d , e , c)) → cong (put a d e) (by-no (test a d e) c) })

------------------------------------------------------------------------
-- 3. To start again on the same list, or to read a new one: as many answers

-- `X` on yes, and nothing on no.
On : Bool → Set → Set
On true  X = X
On false X = ⊥

module _ {A B : Set} (O : Observation A) (yes? : A → Bool) (P : Observation B) (e : Lst) (b : B) where

  -- Each way to a yes with each way to `b`. Nothing links the two.
  Each-with-each : Set
  Each-with-each = Σ A λ a → On (yes? a) ((e ⇓ˡ needs O a) × (e ⇓ˡ needs P b))

  private
    bools : Discrete Bool
    bools false false = yes refl
    bools false true  = no false≢true
    bools true  false = no λ e → false≢true (sym e)
    bools true  true  = yes refl

    on-yes : {X : Set} (y : Bool) → (y ≡ true) × X ≅ On y X
    on-yes true  = iso (λ { (_ , x) → x }) (λ x → refl , x) (λ { (e , x) → cong (_, x) (unique bools refl e) }) (λ _ → refl)
    on-yes false = iso (λ { (() , _) }) (λ ()) (λ { (() , _) }) (λ ())

    -- One of the two readings alone, as the source has it.
    alone : {C : Set} (Q : Observation C) (s : Supply) (c : C) → Derivation [] (look Q (listᴸ s e)) c ≅ (e ⇓ˡ needs Q c)
    alone Q s c = source (observed Q s e c [] λ _ _ → refl)

    just-inj : {x y : B} → just x ≡ just y → x ≡ y
    just-inj {x} = cong λ { nothing → x ; (just z) → z }

    answered : (t : Listᴸ) → Derivation [] (mapᵀ just (look P t)) (just b) ≅ Derivation [] (look P t) b
    answered t = ways (same-trans (same-map {f = just} {v = b} (equals P) (maybes (equals P)) (λ _ → just-inj) (meets P t b) []) (same-sym (meets P t b [])))

    one-list new-list : Listᴸ
    one-list = listᴸ (left []) e
    new-list = listᴸ (right []) e

    -- Two demands on lists that share no choice.
    two-lists : (p q : Listᵖ) → Derivation [] (demandᴸ one-list p >>=ᵀ λ _ → demandᴸ new-list q) tt ≅ (e ⇓ˡ p) × (e ⇓ˡ q)
    two-lists p q = flipped (ways together) ∘≅ fresh≅ (asking p) (asking q) e tt tt
      where
      together : [] ⊢ (both-of (demandᴸ one-list p) (demandᴸ new-list q) , (tt , tt)) ≋ ((demandᴸ one-list p >>=ᵀ λ _ → demandᴸ new-list q) , tt)
      together = same-then tts {t = demandᴸ one-list p} (λ _ → same-refl) (λ _ _ _ → refl)
        (same-map {f = λ y → tt , y} tts (pairs tts tts) (λ _ _ → refl) (λ _ → same-refl)) []

  -- The yes alone is kept, and the SAME list is read again from no decisions.
  restart≅ : Unlinked [] (mapᵀ yes? (look O (listᴸ [] e))) (resume O yes? P (listᴸ [] e)) (just b) ≅ Each-with-each
  restart≅ = yes-only ∘≅ ×≅ (forgetting O yes? (listᴸ [] e) true []) (answered (listᴸ [] e) ∘≅ alone P [] b) ∘≅ spread ∘≅ Σ≅ λ a →
      ×≅ id≅ (×≅ (part≅ a) id≅) ∘≅ on-yes (yes? a)
    where
    T = mapᵀ yes? (look O (listᴸ [] e))
    part≅ : (a : A) → Derivation [] (demandᴸ (listᴸ [] e) (needs O a)) tt ≅ (e ⇓ˡ needs O a)
    part≅ a = source (part-reads [] e (needs O a) [] λ _ _ → refl)
    yes-only : Unlinked [] T (resume O yes? P (listᴸ [] e)) (just b) ≅ Derivation [] T true × Derivation [] (mapᵀ just (look P (listᴸ [] e))) (just b)
    yes-only = iso (λ { (true , x) → x ; (false , _ , n) → ⊥-elim (nothing≢just n) }) (λ x → true , x)
      (λ { (true , x) → refl ; (false , _ , n) → ⊥-elim (nothing≢just n) }) (λ _ → refl)
    spread : {X : Set} {Y Z : A → Set} → (Σ A λ a → Y a × Z a) × X ≅ Σ A λ a → Z a × (Y a × X)
    spread = iso (λ { ((a , y , z) , x) → a , z , y , x }) (λ { (a , z , y , x) → (a , y , z) , x }) (λ _ → refl) (λ _ → refl)

  -- A new evaluation of the list is read, and the decisions are handed on as they should be.
  new-list≅ : Derivation [] (asked-then O yes? P one-list new-list) (just b) ≅ Each-with-each
  new-list≅ = subst (λ u → Derivation [] u (just b) ≅ Each-with-each) (forget O yes? P one-list new-list)
    (then≅ [] K _ ∘≅ only-b ∘≅ Σ≅ λ a → at a (yes? a) refl)
    where
    K = kept-then O yes? P one-list new-list
    only-b : (Σ (A × Maybe B) λ w → Σ (Derivation [] K w) λ d → snd w ≡ just b) ≅ Σ A λ a → Derivation [] K (a , just b)
    only-b = iso (λ { ((a , _) , d , refl) → a , d }) (λ { (a , d) → (a , just b) , d , refl }) (λ { (_ , _ , refl) → refl }) (λ _ → refl)
    at : (a : A) (y : Bool) → yes? a ≡ y → Derivation [] K (a , just b) ≅ On y ((e ⇓ˡ needs O a) × (e ⇓ˡ needs P b))
    at a true  h = ways (in-turn O yes? P one-list new-list a b h []) ∘≅ two-lists (needs O a) (needs P b)
    at a false h = nobody (not-after-no O yes? P one-list new-list a b h []) (λ ())

  -- So a client that keeps the yes alone behaves as if the list had been computed anew.
  as-if-new : Unlinked [] (mapᵀ yes? (look O (listᴸ [] e))) (resume O yes? P (listᴸ [] e)) (just b) ≅ Derivation [] (asked-then O yes? P one-list new-list) (just b)
  as-if-new = restart≅ ∘≅ flipped new-list≅
