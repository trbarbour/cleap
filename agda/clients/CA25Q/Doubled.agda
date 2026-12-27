{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25Q, CA24D's form with each choice made twice (`doubled`). All its evidence comes
-- in the order of the first form (`doubled-order`), so CA25Q.Forms applies to the two.
module CA25Q.Doubled where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.States using (decided-here)
open import Meaning.Demand using (Val)
open import CA10J.Linked
open import CA17A.Order using (Success; SuccessC; successes; successesC; cost; costC; on-left; on-right)
open import CA17A.Sorting using (map; map-++; sort; sort-map)
open import CA18A.Occurrences using (in-order)
open import CA19I.Stores using (Origin; origins)
open import CA24D.Compiled using (again)
open import CA24D.Projection using (map-map; map-same)

private variable
  A : Set
  v : A

private
  joined : {a b : A} {as bs : List A} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
  joined refl refl = refl

------------------------------------------------------------------------
-- Each choice made twice. The same proof as there, in a form that can be opened.

private
  stay : {d m : Maybe Bool} {δ : Decisions} {i : ID} {l r : Tree A} → m ≡ d → DerivationC d δ i l r v ≅ DerivationC m δ i l r v
  stay refl = id≅

same-derivations : (δ : Decisions) (t : Tree A) → Derivation δ t v ≅ Derivation δ (again t) v
in-cases : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ d
         → DerivationC d δ i l r v ≅ DerivationC d δ i (choice i (again l) fail) (choice i fail (again r)) v
same-derivations δ (ret _)        = id≅
same-derivations δ fail           = id≅
same-derivations δ (choice i l r) = in-cases (decided i δ) δ i l r refl
in-cases (just false) δ i l r e = same-derivations δ l ∘≅ stay {i = i} {again l} {fail} e
in-cases (just true)  δ i l r e = same-derivations δ r ∘≅ stay {i = i} {fail} {again r} e
in-cases nothing      δ i l r e = (same-derivations ((i , false) ∷ δ) l ∘≅ stay {i = i} {again l} {fail} (decided-here i false δ))
                                ⊎≅ (same-derivations ((i , true) ∷ δ) r ∘≅ stay {i = i} {fail} {again r} (decided-here i true δ))

doubled : Linked → Linked
doubled p = linked (ty p) (source p) (again (shape p)) (λ v → link p v ∘≅ same-derivations [] (shape p))

private
  -- A derivation with its price, there and here.
  Priced : (D : A → Set) → Set
  Priced {A} D = Σ A D × Nat

  over : {D E : A → Set} → ({v : A} → D v → E v) → Priced D → Priced E
  over f ((v , d) , c) = (v , f d) , c

  dearer : {D E : A → Set} → ({v : A} → D v → E v) → Priced D → Priced E
  dearer f ((v , d) , c) = (v , f d) , suc c

  with-cost : (δ : Decisions) (t : Tree A) → Success δ t → Priced (Derivation δ t)
  with-cost δ t o = o , cost δ t o

  _⊹_ : {xs ys us ws : List A} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
  refl ⊹ refl = refl

  Twice : (δ : Decisions) (t : Tree A) → Set
  Twice {A} δ t = map (with-cost δ (again t)) (successes δ (again t)) ≡ map (over (λ d → to (same-derivations δ t) d)) (map (with-cost δ t) (successes δ t))

  -- A choice that was made before is no choice, on either side.
  on-false : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (e : m ≡ just false)
           → map (λ o → o , costC m δ i l r o) (successesC m δ i l r) ≡ map (over (λ d → to (stay {i = i} {l} {r} e) d)) (map (with-cost δ l) (successes δ l))
  on-false .(just false) δ i l r refl = sym (unchanged (map (with-cost δ l) (successes δ l)))
    where
    unchanged : (xs : List (Priced (Derivation δ l))) → map (over (λ d → d)) xs ≡ xs
    unchanged []       = refl
    unchanged (x ∷ xs) = cong (x ∷_) (unchanged xs)
  on-true : (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (e : m ≡ just true)
          → map (λ o → o , costC m δ i l r o) (successesC m δ i l r) ≡ map (over (λ d → to (stay {i = i} {l} {r} e) d)) (map (with-cost δ r) (successes δ r))
  on-true .(just true) δ i l r refl = sym (unchanged (map (with-cost δ r) (successes δ r)))
    where
    unchanged : (xs : List (Priced (Derivation δ r))) → map (over (λ d → d)) xs ≡ xs
    unchanged []       = refl
    unchanged (x ∷ xs) = cong (x ∷_) (unchanged xs)

  -- One side of an open choice, for any functions that fit together.
  one-side : {X X′ P P′ Z Z′ Q Q′ : Set} (w : X → P) (w′ : X′ → P′) (u : P → P′) (into : X → Z) (into′ : X′ → Z′) (pair : Z → Q) (pair′ : Z′ → Q′) (up : P′ → Q′) (g : Q → Q′)
           → ((x : X′) → pair′ (into′ x) ≡ up (w′ x)) → ((x : X) → up (u (w x)) ≡ g (pair (into x)))
           → (xs : List X) (xs′ : List X′) → map w′ xs′ ≡ map u (map w xs) → map pair′ (map into′ xs′) ≡ map g (map pair (map into xs))
  one-side w w′ u into into′ pair pair′ up g h h′ xs xs′ e = trans (there xs′) (trans (cong (map up) e) (here xs))
    where
    there : (ys : List _) → map pair′ (map into′ ys) ≡ map up (map w′ ys)
    there []       = refl
    there (y ∷ ys) = joined (h y) (there ys)
    here : (ys : List _) → map up (map u (map w ys)) ≡ map g (map pair (map into ys))
    here []       = refl
    here (y ∷ ys) = joined (h′ y) (here ys)

  twice  : (δ : Decisions) (t : Tree A) → Twice δ t
  twiceC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (e : decided i δ ≡ d)
         → let l′ = choice i (again l) fail ; r′ = choice i fail (again r) in
           map (λ o → o , costC d δ i l′ r′ o) (successesC d δ i l′ r′) ≡ map (over (λ x → to (in-cases d δ i l r e) x)) (map (λ o → o , costC d δ i l r o) (successesC d δ i l r))
  twice δ (ret _)        = refl
  twice δ fail           = refl
  twice δ (choice i l r) = twiceC (decided i δ) δ i l r refl
  twiceC (just false) δ i l r e = trans (on-false (decided i δ) δ i (again l) fail e)
    (trans (cong (map (over (λ x → to (stay {i = i} {again l} {fail} e) x))) (twice δ l)) (map-map (over (λ x → to (stay {i = i} {again l} {fail} e) x)) (over (λ x → to (same-derivations δ l) x)) (map (with-cost δ l) (successes δ l))))
  twiceC (just true)  δ i l r e = trans (on-true (decided i δ) δ i fail (again r) e)
    (trans (cong (map (over (λ x → to (stay {i = i} {fail} {again r} e) x))) (twice δ r)) (map-map (over (λ x → to (stay {i = i} {fail} {again r} e) x)) (over (λ x → to (same-derivations δ r) x)) (map (with-cost δ r) (successes δ r))))
  twiceC {A} nothing  δ i l r e = trans (map-++ pair′ (map (on-left δ i l′ r′) (successes δ₀ l′)) (map (on-right δ i l′ r′) (successes δ₁ r′)))
    (trans (one-side (with-cost δ₀ l) (with-cost δ₀ l′) (over here) (on-left δ i l r) (on-left δ i l′ r′) pair pair′ (dearer inl) g (λ _ → refl) (λ _ → refl) (successes δ₀ l) (successes δ₀ l′) on-l
          ⊹ one-side (with-cost δ₁ r) (with-cost δ₁ r′) (over there) (on-right δ i l r) (on-right δ i l′ r′) pair pair′ (dearer inr) g (λ _ → refl) (λ _ → refl) (successes δ₁ r) (successes δ₁ r′) on-r)
      (trans (sym (map-++ g (map pair (map (on-left δ i l r) (successes δ₀ l))) (map pair (map (on-right δ i l r) (successes δ₁ r)))))
        (cong (map g) (sym (map-++ pair (map (on-left δ i l r) (successes δ₀ l)) (map (on-right δ i l r) (successes δ₁ r)))))))
    where
    δ₀ = (i , false) ∷ δ
    δ₁ = (i , true) ∷ δ
    l′ = choice i (again l) fail
    r′ = choice i fail (again r)
    pair : SuccessC nothing δ i l r → Priced (DerivationC nothing δ i l r)
    pair o = o , costC nothing δ i l r o
    pair′ : SuccessC nothing δ i l′ r′ → Priced (DerivationC nothing δ i l′ r′)
    pair′ o = o , costC nothing δ i l′ r′ o
    g : Priced (DerivationC nothing δ i l r) → Priced (DerivationC nothing δ i l′ r′)
    g = over (λ x → to (in-cases nothing δ i l r e) x)
    stay₀ : {v : A} → Derivation δ₀ (again l) v → Derivation δ₀ l′ v
    stay₀ = to (stay {i = i} {again l} {fail} (decided-here i false δ))
    stay₁ : {v : A} → Derivation δ₁ (again r) v → Derivation δ₁ r′ v
    stay₁ = to (stay {i = i} {fail} {again r} (decided-here i true δ))
    here : {v : A} → Derivation δ₀ l v → Derivation δ₀ l′ v
    here x = stay₀ (to (same-derivations δ₀ l) x)
    there : {v : A} → Derivation δ₁ r v → Derivation δ₁ r′ v
    there x = stay₁ (to (same-derivations δ₁ r) x)
    on-l : map (with-cost δ₀ l′) (successes δ₀ l′) ≡ map (over here) (map (with-cost δ₀ l) (successes δ₀ l))
    on-l = trans (on-false (decided i δ₀) δ₀ i (again l) fail (decided-here i false δ))
      (trans (cong (map (over stay₀)) (twice δ₀ l)) (map-map (over stay₀) (over (λ x → to (same-derivations δ₀ l) x)) (map (with-cost δ₀ l) (successes δ₀ l))))
    on-r : map (with-cost δ₁ r′) (successes δ₁ r′) ≡ map (over there) (map (with-cost δ₁ r) (successes δ₁ r))
    on-r = trans (on-true (decided i δ₁) δ₁ i fail (again r) (decided-here i true δ))
      (trans (cong (map (over stay₁)) (twice δ₁ r)) (map-map (over stay₁) (over (λ x → to (same-derivations δ₁ r) x)) (map (with-cost δ₁ r) (successes δ₁ r))))

  -- Lists that agree with their prices are sorted alike.
  over-first : {D E : A → Set} → ({v : A} → D v → E v) → Σ A D → Σ A E
  over-first f (v , d) = v , f d

  through : (key : Nat → Nat) {X : Set} (c : X → Nat) (xs : List X) → sort (λ o → key (c o)) xs ≡ map fst (sort (λ x → key (snd x)) (map (λ o → o , c o) xs))
  through key c xs = trans (sym (as-is (sort (λ o → key (c o)) xs))) (trans (sym (map-map fst (λ o → o , c o) (sort (λ o → key (c o)) xs)))
    (cong (map fst) (sym (sort-map (λ x → key (snd x)) (λ o → o , c o) xs))))
    where
    as-is : (ys : List _) → map (λ o → o) ys ≡ ys
    as-is []       = refl
    as-is (y ∷ ys) = cong (y ∷_) (as-is ys)

  sort-over : {D E : A → Set} (key : Nat → Nat) (f : {v : A} → D v → E v) (xs : List (Priced D))
            → map fst (sort (λ x → key (snd x)) (map (over {D = D} {E} f) xs)) ≡ map (over-first {D = D} {E} f) (map fst (sort (λ x → key (snd x)) xs))
  sort-over {D = D} {E} key f xs = trans (cong (map fst) (sort-map (λ x → key (snd x)) (over {D = D} {E} f) xs))
    (trans (map-map fst (over {D = D} {E} f) (sort (λ x → key (snd x)) xs)) (sym (map-map (over-first {D = D} {E} f) fst (sort (λ x → key (snd x)) xs))))

  sorted : (key : Nat → Nat) (δ : Decisions) (t : Tree A)
         → sort (λ o → key (cost δ (again t) o)) (successes δ (again t))
         ≡ map (over-first {D = Derivation δ t} {Derivation δ (again t)} (λ d → to (same-derivations δ t) d)) (sort (λ o → key (cost δ t o)) (successes δ t))
  sorted key δ t = trans (through key (cost δ (again t)) (successes δ (again t))) (trans (cong (λ xs → map fst (sort (λ x → key (snd x)) xs)) (twice δ t))
    (trans (sort-over key (λ d → to (same-derivations δ t) d) (map (with-cost δ t) (successes δ t)))
      (cong (map (over-first (λ d → to (same-derivations δ t) d))) (sym (through key (cost δ t) (successes δ t))))))

-- The evidence comes in the same order, one for one.
doubled-order : (p : Linked) (first : Nat) → origins p first ≡ origins (doubled p) first
doubled-order p first = sym (trans (cong (map read′) (sorted (max first) [] (shape p)))
  (trans (map-map read′ (over-first conv) (in-order first (shape p))) (map-same back (in-order first (shape p)))))
  where
  conv : {v : Val (ty p)} → Derivation [] (shape p) v → Derivation [] (again (shape p)) v
  conv d = to (same-derivations [] (shape p)) d
  read′ : Success [] (again (shape p)) → Origin p
  read′ (v , d) = v , from (link (doubled p) v) d
  back : (o : Success [] (shape p)) → read′ (over-first conv o) ≡ (fst o , from (link p (fst o)) (snd o))
  back (v , d) = cong (λ d → v , from (link p v) d) (from-to (same-derivations [] (shape p)) d)
