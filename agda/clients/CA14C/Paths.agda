{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14C, the paths. The successful paths of a program correspond one to one to
-- the satisfying rows. First for any keys and any earlier decisions, where a row must
-- also keep to the decisions, then for distinct keys that nothing has decided.
module CA14C.Paths where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program

private variable
  A B C D : Set

------------------------------------------------------------------------
-- The Boolean test against the propositions

_≟ᵇ_ : Discrete Bool
false ≟ᵇ false = yes refl
false ≟ᵇ true  = no λ ()
true  ≟ᵇ false = no λ ()
true  ≟ᵇ true  = yes refl

bits≟ : (n : Nat) → Discrete (Bits n)
bits≟ zero    _       _       = yes refl
bits≟ (suc n) (a , σ) (c , τ) = pairwise (a ≟ᵇ c) (bits≟ n σ τ)
  where
  pairwise : Dec (a ≡ c) → Dec (σ ≡ τ) → Dec ((a , σ) ≡ (c , τ))
  pairwise (yes refl) (yes refl) = yes refl
  pairwise (no ¬e)    _          = no λ e → ¬e (cong fst e)
  pairwise (yes _)    (no ¬e)    = no λ e → ¬e (cong snd e)

Sat-unique : (n : Nat) (ρ : Bits n) (gs : Guards n) (p q : Sat n ρ gs) → p ≡ q
Sat-unique n ρ []       p       q       = refl
Sat-unique n ρ (g ∷ gs) (h , p) (k , q) = pair (holds g h k) (Sat-unique n ρ gs p q)
  where
  holds : (g : Atom n) (h k : Holds n ρ g) → h ≡ k
  holds (s ≐ t) h k = unique _≟ᵇ_ h k
  holds (s ≠ t) h k = unique _≟ᵇ_ h k
  pair : {x x′ : A} {y y′ : B} → x ≡ x′ → y ≡ y′ → (x , y) ≡ (x′ , y′)
  pair refl refl = refl

same-bit≅ : (a b : Bool) → (same-bit a b ≡ true) ≅ (a ≡ b)
same-bit≅ a b = iso (there a b) (back a b) (λ p → unique _≟ᵇ_ _ p) (λ p → unique _≟ᵇ_ _ p)
  where
  there : (a b : Bool) → same-bit a b ≡ true → a ≡ b
  there false false _ = refl
  there false true  ()
  there true  false ()
  there true  true  _ = refl
  back : (a b : Bool) → a ≡ b → same-bit a b ≡ true
  back false .false refl = refl
  back true  .true  refl = refl

check≅ : (n : Nat) (ρ : Bits n) (g : Atom n) → (check n ρ g ≡ true) ≅ Holds n ρ g
check≅ n ρ (s ≐ t) = same-bit≅ (value n ρ s) (value n ρ t)
check≅ n ρ (s ≠ t) = same-bit≅ (value n ρ s) (flip (value n ρ t))

and≅ : (p q : Bool) → ((p && q) ≡ true) ≅ (p ≡ true) × (q ≡ true)
and≅ true  q = iso (λ e → refl , e) snd (λ _ → refl) (λ { (e , f) → cong (_, f) (unique _≟ᵇ_ refl e) })
and≅ false q = iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })

reflect : (n : Nat) (gs : Guards n) (ρ : Bits n) → (satisfies n gs ρ ≡ true) ≅ Sat n ρ gs
reflect n []       ρ = iso (λ _ → tt) (λ _ → refl) (λ e → unique _≟ᵇ_ refl e) (λ _ → refl)
reflect n (g ∷ gs) ρ = and≅ (check n ρ g) (satisfies n gs ρ) ∘≅ ×≅ (check≅ n ρ g) (reflect n gs ρ)

------------------------------------------------------------------------
-- After the draws there is no choice, so the decisions don't matter any more

when-paths : (b : Bool) (δ : Decisions) (t : Tree A) (v : A) → Derivation δ (when b t) v ≅ (b ≡ true) × Derivation δ t v
when-paths true  δ t v = iso (λ d → refl , d) snd (λ _ → refl) (λ { (e , d) → cong (_, d) (unique _≟ᵇ_ refl e) })
when-paths false δ t v = iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })

test-paths : (n : Nat) (gs : Guards n) (ρ : Bits n) (δ : Decisions) (w v : A)
           → Derivation δ (test n gs ρ (ret w)) v ≅ Sat n ρ gs × (w ≡ v)
test-paths n []       ρ δ w v = iso (λ e → tt , e) snd (λ _ → refl) (λ _ → refl)
test-paths n (g ∷ gs) ρ δ w v = when-paths (check n ρ g) δ _ v ∘≅ ×≅ (check≅ n ρ g) (test-paths n gs ρ δ w v) ∘≅
  iso (λ { (h , s , e) → (h , s) , e }) (λ { ((h , s) , e) → h , s , e }) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- The draws, for any keys and any decisions made before

-- The row keeps to what was decided, before the program or by its own earlier draws.
Fits  : (n : Nat) → Decisions → Keys n → Bits n → Set
FitsC : Maybe Bool → (n : Nat) → Decisions → ID → Keys n → Bool → Bits n → Set
Fits zero    δ _        _       = ⊤
Fits (suc n) δ (i , is) (b , ρ) = FitsC (decided i δ) n δ i is b ρ
FitsC (just c) n δ i is b ρ = (c ≡ b) × Fits n δ is ρ
FitsC nothing  n δ i is b ρ = Fits n ((i , b) ∷ δ) is ρ

module _ {A : Set} {v : A} where

  draw-paths : (n : Nat) (δ : Decisions) (ks : Keys n) (k : Bits n → Tree A) (D : Bits n → Set)
             → ((δ : Decisions) (ρ : Bits n) → Derivation δ (k ρ) v ≅ D ρ)
             → Derivation δ (draw n ks k) v ≅ Σ (Bits n) λ ρ → Fits n δ ks ρ × D ρ
  drawC-paths : (c : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (is : Keys n) (k : Bits (suc n) → Tree A) (D : Bits (suc n) → Set)
              → ((δ : Decisions) (ρ : Bits (suc n)) → Derivation δ (k ρ) v ≅ D ρ)
              → DerivationC c δ i (draw n is λ ρ → k (false , ρ)) (draw n is λ ρ → k (true , ρ)) v
              ≅ Σ (Bits (suc n)) λ { (b , ρ) → FitsC c n δ i is b ρ × D (b , ρ) }
  draw-paths zero    δ _        k D e = e δ tt ∘≅ iso (λ d → tt , tt , d) (λ { (_ , _ , d) → d }) (λ _ → refl) (λ _ → refl)
  draw-paths (suc n) δ (i , is) k D e = drawC-paths (decided i δ) n δ i is k D e
  drawC-paths (just false) n δ i is k D e = draw-paths n δ is (λ ρ → k (false , ρ)) (λ ρ → D (false , ρ)) (λ δ ρ → e δ (false , ρ)) ∘≅
    iso (λ { (ρ , f , d) → (false , ρ) , (refl , f) , d }) (λ { ((.false , ρ) , (refl , f) , d) → ρ , f , d })
        (λ _ → refl) (λ { ((.false , ρ) , (refl , f) , d) → refl })
  drawC-paths (just true)  n δ i is k D e = draw-paths n δ is (λ ρ → k (true , ρ)) (λ ρ → D (true , ρ)) (λ δ ρ → e δ (true , ρ)) ∘≅
    iso (λ { (ρ , f , d) → (true , ρ) , (refl , f) , d }) (λ { ((.true , ρ) , (refl , f) , d) → ρ , f , d })
        (λ _ → refl) (λ { ((.true , ρ) , (refl , f) , d) → refl })
  drawC-paths nothing      n δ i is k D e =
    (draw-paths n _ is _ (λ ρ → D (false , ρ)) (λ δ ρ → e δ (false , ρ)) ⊎≅ draw-paths n _ is _ (λ ρ → D (true , ρ)) (λ δ ρ → e δ (true , ρ))) ∘≅
    iso (λ { (inl (ρ , x)) → (false , ρ) , x ; (inr (ρ , x)) → (true , ρ) , x })
        (λ { ((false , ρ) , x) → inl (ρ , x) ; ((true , ρ) , x) → inr (ρ , x) })
        (λ { (inl _) → refl ; (inr _) → refl })
        (λ { ((false , ρ) , x) → refl ; ((true , ρ) , x) → refl })

-- The exact statement without a hypothesis on the keys
all-paths : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (f : Bits n → A) (v : A)
          → Derivation δ (program n ks gs f) v ≅ Σ (Bits n) λ ρ → Fits n δ ks ρ × (Sat n ρ gs × (f ρ ≡ v))
all-paths n δ ks gs f v = draw-paths n δ ks _ (λ ρ → Sat n ρ gs × (f ρ ≡ v)) λ δ ρ → test-paths n gs ρ δ (f ρ) v

------------------------------------------------------------------------
-- Distinct keys, none of them decided

Undecided : (n : Nat) → Decisions → Keys n → Set
Undecided zero    δ _        = ⊤
Undecided (suc n) δ (i , is) = (decided i δ ≡ nothing) × Undecided n δ is

none-decided : (n : Nat) (ks : Keys n) → Undecided n [] ks
none-decided zero    _        = tt
none-decided (suc n) (_ , is) = refl , none-decided n is

still-undecided : (n : Nat) (i : ID) (b : Bool) (δ : Decisions) (js : Keys n) → Apart n i js → Undecided n δ js → Undecided n ((i , b) ∷ δ) js
still-undecided zero    i b δ _        a       u       = tt
still-undecided (suc n) i b δ (j , js) (a , r) (u , w) = passes a , still-undecided n i b δ js r w
  where
  passes : sameID j i ≡ false → decided j ((i , b) ∷ δ) ≡ nothing
  passes a with sameID j i
  passes () | true
  passes a  | false = u

fits : (n : Nat) (δ : Decisions) (ks : Keys n) → Distinct n ks → Undecided n δ ks → (ρ : Bits n) → Fits n δ ks ρ ≅ ⊤
fits zero    δ _        d       u       ρ       = id≅
fits (suc n) δ (i , is) (a , d) (u , w) (b , ρ) = subst (λ c → FitsC c n δ i is b ρ ≅ ⊤) (sym u)
  (fits n ((i , b) ∷ δ) is d (still-undecided n i b δ is a w) ρ)

module _ (n : Nat) (δ : Decisions) (ks : Keys n) (d : Distinct n ks) (u : Undecided n δ ks) (gs : Guards n) where

  -- For any result made from the row: one path for each satisfying row that gives it
  result-paths : (f : Bits n → A) (v : A) → Derivation δ (program n ks gs f) v ≅ Σ (Bits n) λ ρ → Sat n ρ gs × (f ρ ≡ v)
  result-paths f v = all-paths n δ ks gs f v ∘≅ Σ≅ λ ρ → ×≅ (fits n δ ks d u ρ) id≅ ∘≅ iso snd (λ x → tt , x) (λ _ → refl) (λ _ → refl)

  -- With the row itself as the label: one path for each satisfying row, and none for the others
  row-paths : (ρ : Bits n) → Derivation δ (program n ks gs λ ρ → ρ) ρ ≅ Sat n ρ gs
  row-paths ρ = result-paths (λ ρ → ρ) ρ ∘≅ iso
    (λ { (.ρ , s , refl) → s }) (λ s → ρ , s , refl) (λ { (.ρ , s , refl) → refl }) (λ _ → refl)

  -- All of them together
  paths≅models : Σ (Bits n) (Derivation δ (program n ks gs λ ρ → ρ)) ≅ Σ (Bits n) λ ρ → Sat n ρ gs
  paths≅models = Σ≅ row-paths

------------------------------------------------------------------------
-- `models` lists each satisfying row once

map-in : (f : A → B) (xs : List A) (y : B) → y ∈ map f xs ≅ Σ A λ x → (x ∈ xs) × (f x ≡ y)
map-in f []       y = iso (λ ()) (λ { (_ , () , _) }) (λ ()) (λ { (_ , () , _) })
map-in f (x ∷ xs) y = (id≅ ⊎≅ map-in f xs y) ∘≅ iso
  (λ { (inl e) → x , inl refl , e ; (inr (z , m , e)) → z , inr m , e })
  (λ { (.x , inl refl , e) → inl e ; (z , inr m , e) → inr (z , m , e) })
  (λ { (inl _) → refl ; (inr _) → refl })
  (λ { (.x , inl refl , e) → refl ; (z , inr m , e) → refl })

select-in : (p : A → Bool) (xs : List A) (y : A) → y ∈ select p xs ≅ (y ∈ xs) × (p y ≡ true)
select-in p []       y = iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })
select-in {A} p (x ∷ xs) y = here (p x) refl
  where
  split : ((x ≡ y) × (p y ≡ true)) ⊎ ((y ∈ xs) × (p y ≡ true)) ≅ (y ∈ (x ∷ xs)) × (p y ≡ true)
  split = iso (λ { (inl (e , q)) → inl e , q ; (inr (m , q)) → inr m , q }) (λ { (inl e , q) → inl (e , q) ; (inr m , q) → inr (m , q) })
              (λ { (inl _) → refl ; (inr _) → refl }) (λ { (inl _ , _) → refl ; (inr _ , _) → refl })
  kept : p x ≡ true → (x ≡ y) ≅ (x ≡ y) × (p y ≡ true)
  kept q = iso (λ { refl → refl , q }) fst (λ { refl → refl }) (λ { (refl , q′) → cong (refl ,_) (unique _≟ᵇ_ q q′) })
  out : p x ≡ false → (x ≡ y) → (p y ≡ true) → ⊥
  out q refl q′ = clash (trans (sym q) q′)
    where
    clash : false ≡ true → ⊥
    clash ()
  here : (b : Bool) → p x ≡ b → y ∈ keep-if b x (select p xs) ≅ (y ∈ (x ∷ xs)) × (p y ≡ true)
  here true  q = (kept q ⊎≅ select-in p xs y) ∘≅ split
  here false q = select-in p xs y ∘≅ iso inr (λ { (inl (e , q′)) → ⊥-elim (out q e q′) ; (inr z) → z }) (λ _ → refl)
                   (λ { (inl (e , q′)) → ⊥-elim (out q e q′) ; (inr _) → refl }) ∘≅ split

rows-in : (n : Nat) (ρ : Bits n) → ρ ∈ rows n ≅ ⊤
rows-in zero    tt      = iso (λ _ → tt) (λ _ → inl refl) (λ { (inl e) → cong inl (one-proof e) }) (λ _ → refl)
  where
  one-proof : (e : tt ≡ tt) → refl ≡ e
  one-proof e = unique (λ _ _ → yes refl) refl e
rows-in (suc n) (b , ρ) = ∈-++ (map (false ,_) (rows n)) ∘≅ (map-in _ (rows n) _ ⊎≅ map-in _ (rows n) _) ∘≅ side b refl
  where
  Side : Bool → Set
  Side c = Σ (Bits n) λ σ → (σ ∈ rows n) × ((c , σ) ≡ (b , ρ))
  this : (Σ (Bits n) λ σ → (σ ∈ rows n) × ((b , σ) ≡ (b , ρ))) ≅ ⊤
  this = Σ≅ (λ σ → ×≅ (rows-in n σ) (tails σ)) ∘≅ iso (λ _ → tt) (λ _ → ρ , tt , refl) (λ { (.ρ , _ , refl) → refl }) (λ _ → refl)
    where
    tails : (σ : Bits n) → ((b , σ) ≡ (b , ρ)) ≅ (σ ≡ ρ)
    tails σ = iso (cong snd) (cong (b ,_)) (λ e → unique (bits≟ (suc n)) _ e) (λ e → unique (bits≟ n) _ e)
  side : (c : Bool) → b ≡ c → Side false ⊎ Side true ≅ ⊤
  side false e = iso (λ _ → tt) (λ _ → inl (subst Side e (from this tt)))
    (λ { (inl x) → cong inl (only e x) ; (inr (_ , _ , f)) → ⊥-elim (wrong (trans (cong fst f) e)) }) (λ _ → refl)
    where
    wrong : true ≡ false → ⊥
    wrong ()
    only : {c : Bool} (e : b ≡ c) (x : Side c) → subst Side e (from this tt) ≡ x
    only refl x = from-to this x
  side true  e = iso (λ _ → tt) (λ _ → inr (subst Side e (from this tt)))
    (λ { (inr x) → cong inr (only e x) ; (inl (_ , _ , f)) → ⊥-elim (wrong (trans (cong fst f) e)) }) (λ _ → refl)
    where
    wrong : false ≡ true → ⊥
    wrong ()
    only : {c : Bool} (e : b ≡ c) (x : Side c) → subst Side e (from this tt) ≡ x
    only refl x = from-to this x

models-once : (n : Nat) (gs : Guards n) (ρ : Bits n) → ρ ∈ models n gs ≅ Sat n ρ gs
models-once n gs ρ = select-in (satisfies n gs) (rows n) ρ ∘≅ ×≅ (rows-in n ρ) (reflect n gs ρ) ∘≅ iso snd (λ s → tt , s) (λ _ → refl) (λ _ → refl)
