{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10F: what the search of each member returns, for every number and EVERY
-- fuel, without a tree, an identity or a set of decisions. `closed` proves it of the
-- generated programs by following the search. The source isn't used here.
module CA10F.Closed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Kics.Supplies using (Below; own; below-left; below-right; own-right; within; sides)
open import Kics.Examples
open import Meaning.Demand using (Val)
open import Link.States using (decided-here; decided-other; same-id)
open import Search.Programs using (numᴸ)
open import CA10F.Workload

------------------------------------------------------------------------
-- The closed form. `walk f m K`: draw from m down to 0 with the fuel `f`, and go on
-- with the number drawn and the fuel that is left. Each number but 0 is one more
-- open choice; 0 comes free with 1.

walk : {A : Set} → Nat → Nat → (Nat → Nat → Outcome A) → Outcome A
walk f       zero    K = K zero f
walk zero    (suc m) K = outcome [] cut
walk (suc f) (suc m) K = join (K (suc m) f) (walk f m K)

single : {A : Set} → A → Outcome A
single a = outcome (a ∷ []) exhausted

expected : (f : Family) (n fuel : Nat) → Outcome (Val (type f))
expected full        n fuel = walk fuel n λ x f → walk f x λ y _ → single (x , y)
expected lazy-first  n fuel = walk fuel n λ x _ → single x
expected lazy-second n fuel = walk fuel n λ x f → walk f x λ y _ → single y
expected independent n fuel = walk fuel n λ x f → walk f n λ b g → walk g b λ y _ → single (x , y)
expected chain       n fuel = walk fuel n λ x _ → single x

------------------------------------------------------------------------
-- Decisions about the identities below one supply

next : Supply → Supply
next s = left (right s)

-- Nothing is decided below `s`; and nothing has changed but below `s`.
Open : Supply → Decisions → Set
Open s δ = (i : ID) → Below s i → decided i δ ≡ nothing

Keeps : Supply → Decisions → Decisions → Set
Keeps s δ δ′ = (i : ID) → (Below s i → ⊥) → decided i δ′ ≡ decided i δ

-- `δ` makes `upTo m` at the supply `s` the number `v`.
Reaches : Supply → Nat → Nat → Decisions → Set
Reaches s zero    v δ = zero ≡ v
Reaches s (suc m) v δ = ((decided s δ ≡ just false) × (suc m ≡ v)) ⊎ ((decided s δ ≡ just true) × Reaches (next s) m v δ)

private
  below-next : (s : Supply) {i : ID} → Below (next s) i → Below s i
  below-next s b = below-right s (below-left (right s) b)

  not-next : (s : Supply) → Below (next s) s → ⊥
  not-next s b = own-right s (below-left (right s) b)

  open-next : (s : Supply) (δ : Decisions) → Open s δ → Open (next s) ((s , true) ∷ δ)
  open-next s δ o i b = trans (decided-other i s true δ λ { refl → not-next s b }) (o i (below-next s b))

  keeps-one : (s : Supply) (c : Bool) (δ : Decisions) → Keeps s δ ((s , c) ∷ δ)
  keeps-one s c δ i n = decided-other i s c δ λ { refl → n (own s) }

  reaches-kept : (s : Supply) (m v : Nat) (δ δ′ : Decisions) → ((i : ID) → Below s i → decided i δ′ ≡ decided i δ)
               → Reaches s m v δ → Reaches s m v δ′
  reaches-kept s zero    v δ δ′ k r             = r
  reaches-kept s (suc m) v δ δ′ k (inl (d , e)) = inl (trans (k s (own s)) d , e)
  reaches-kept s (suc m) v δ δ′ k (inr (d , r)) = inr (trans (k s (own s)) d , reaches-kept (next s) m v δ δ′ (λ i b → k i (below-next s b)) r)

  both≡ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  both≡ f refl refl = refl

------------------------------------------------------------------------
-- The generated `upTo`, wherever something branches on its result

-- `T` asks for its argument first.
Asks : {A : Set} → (Natᴸ → Tree A) → Set
Asks T = (i : ID) (l r : Natᴸ) → T (choiceᴺ i l r) ≡ choice i (T l) (T r)

module _ {A : Set} (T : Natᴸ → Tree A) (asks : Asks T) where

  -- Its choices are open: the search walks through them.
  drawn : (K : Nat → Nat → Outcome A) (m : Nat) (s : Supply) (f : Nat) (δ : Decisions) → Open s δ
        → ((v f′ : Nat) (δ′ : Decisions) → Reaches s m v δ′ → Keeps s δ δ′ → search f′ δ′ (T (numᴸ v)) ≡ K v f′)
        → search f δ (T (upToᴸ s (numᴸ m))) ≡ walk f m K
  drawn K zero    s f δ o h = h zero f δ refl (λ _ _ → refl)
  drawn K (suc m) s f δ o h = trans
    (trans (cong (search f δ) (asks s _ _)) (cong (λ d → searchC d f δ s (T (numᴸ (suc m))) (T (upToᴸ (next s) (numᴸ m)))) (o s (own s))))
    (step f)
    where
    step : (f : Nat) → searchC nothing f δ s (T (numᴸ (suc m))) (T (upToᴸ (next s) (numᴸ m))) ≡ walk f (suc m) K
    step zero    = refl
    step (suc f) = both≡ join
      (h (suc m) f _ (inl (decided-here s false δ , refl)) (keeps-one s false δ))
      (drawn K m (next s) f _ (open-next s δ o) λ v f′ δ′ r k →
        h v f′ δ′ (inr (trans (k s (not-next s)) (decided-here s true δ) , r))
          (λ i n → trans (k i λ b → n (below-next s b)) (keeps-one s true δ i n)))

  -- Its choices are decided: the search follows them, and that costs no fuel.
  followed : (m v : Nat) (s : Supply) (f : Nat) (δ : Decisions) → Reaches s m v δ
           → search f δ (T (upToᴸ s (numᴸ m))) ≡ search f δ (T (numᴸ v))
  followed zero    v s f δ refl = refl
  followed (suc m) v s f δ r = trans (cong (search f δ) (asks s _ _)) (branch r)
    where
    at : Maybe Bool → Outcome A
    at d = searchC d f δ s (T (numᴸ (suc m))) (T (upToᴸ (next s) (numᴸ m)))
    branch : Reaches s (suc m) v δ → at (decided s δ) ≡ search f δ (T (numᴸ v))
    branch (inl (d , refl)) = cong at d
    branch (inr (d , r))    = trans (cong at d) (followed m v (next s) f δ r)

------------------------------------------------------------------------
-- Two places that share no identity

private
  numeral : (m : Nat) → observeNat (numᴸ m) ≡ ret m
  numeral zero    = refl
  numeral (suc m) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (numeral m)

  -- Looking at a number that is there.
  at-numeral : {A : Set} (k : Nat → Tree A) (v f : Nat) (δ : Decisions) → search f δ (observeNat (numᴸ v) >>=ᵀ k) ≡ search f δ (k v)
  at-numeral k v f δ = cong (λ t → search f δ (t >>=ᵀ k)) (numeral v)

module Places (s₁ s₂ : Supply) (apart : (i : ID) → Below s₁ i → Below s₂ i → ⊥) where

  still-open : (δ δ′ : Decisions) → Open s₂ δ → Keeps s₁ δ δ′ → Open s₂ δ′
  still-open δ δ′ o k i b = trans (k i λ a → apart i a b) (o i b)

  still-reached : (m v : Nat) (δ δ′ : Decisions) → Keeps s₂ δ δ′ → Reaches s₁ m v δ → Reaches s₁ m v δ′
  still-reached m v δ δ′ k = reaches-kept s₁ m v δ δ′ λ i b → k i (apart i b)

-- `upTo` of a drawn number that is known by now, read to its end by `k`.
second-draw : {A : Set} (k : Nat → A) (m v : Nat) (s₁ s₂ : Supply) (f : Nat) (δ : Decisions) → Open s₂ δ → Reaches s₁ m v δ
            → search f δ (observeNat (upToᴸ s₂ (upToᴸ s₁ (numᴸ m))) >>=ᵀ λ y → ret (k y)) ≡ walk f v λ y _ → single (k y)
second-draw k m v s₁ s₂ f δ o r = trans
  (followed (λ a → observeNat (upToᴸ s₂ a) >>=ᵀ λ y → ret (k y)) (λ _ _ _ → refl) m v s₁ f δ r)
  (drawn (λ a → observeNat a >>=ᵀ λ y → ret (k y)) (λ _ _ _ → refl) _ v s₂ f δ o λ y f′ δ′ _ _ → at-numeral _ y f′ δ′)

------------------------------------------------------------------------
-- The family

private
  -- The places of the two draws of `triangle`, and of the three of `loose`, as the
  -- generator chose them. Agda compares them with the generated programs below.
  p q : Supply
  p = left (left (left []))
  q = left (left (right (right (left []))))

  q′ q″ : Supply
  q′ = left (left (right (left [])))
  q″ = left (left (right (left (right (left [])))))

  p-q : (i : ID) → Below p i → Below q i → ⊥
  p-q i a b = sides (false ∷ []) (false ∷ false ∷ true ∷ []) (left []) i a b

  empty : (s : Supply) → Open s []
  empty s i b = refl

  module P = Places p q p-q

closed : (f : Family) (n fuel : Nat) → result f n fuel ≡ expected f n fuel
closed full n fuel =
  drawn (λ a → observeNat a >>=ᵀ λ x → observeNat (upToᴸ q (upToᴸ p (numᴸ n))) >>=ᵀ λ y → ret (x , y)) (λ _ _ _ → refl) _
    n p fuel [] (empty p) λ x f δ r k → trans (at-numeral _ x f δ)
    (second-draw (x ,_) n x p q f δ (P.still-open [] δ (empty q) k) r)
closed lazy-first n fuel =
  drawn observeNat (λ _ _ _ → refl) _ n p fuel [] (empty p) λ x f δ _ _ → cong (search f δ) (numeral x)
closed lazy-second n fuel =
  drawn (λ b → observeNat (upToᴸ q b)) (λ _ _ _ → refl) _ n p fuel [] (empty p) λ x f δ _ k →
  drawn observeNat (λ _ _ _ → refl) _ x q f δ (P.still-open [] δ (empty q) k) λ y g ε _ _ → cong (search g ε) (numeral y)
closed independent n fuel =
  drawn (λ a → observeNat a >>=ᵀ λ x → observeNat (upToᴸ q′ (upToᴸ q″ (numᴸ n))) >>=ᵀ λ y → ret (x , y)) (λ _ _ _ → refl) _
    n p fuel [] (empty p) λ x f δ _ k → trans (at-numeral _ x f δ)
    (drawn (λ b → observeNat (upToᴸ q′ b) >>=ᵀ λ y → ret (x , y)) (λ _ _ _ → refl) _ n q″ f δ
      (Places.still-open p q″ (λ i a b → sides (false ∷ []) (false ∷ false ∷ true ∷ false ∷ []) (left []) i a b) [] δ (empty q″) k) λ b g ε _ k′ →
    drawn (λ a → observeNat a >>=ᵀ λ y → ret (x , y)) (λ _ _ _ → refl) _ b q′ g ε
      (Places.still-open q″ q′ (λ i a b → sides [] (false ∷ false ∷ []) (left (right (left []))) i b a) δ ε
        (Places.still-open p q′ (λ i a b → sides (false ∷ []) (false ∷ false ∷ []) (left []) i a b) [] δ (empty q′) k) k′) λ y h ζ _ _ → at-numeral _ y h ζ)
closed chain n fuel =
  drawn observeNat (λ _ _ _ → refl) _ n (left []) fuel [] (empty (left [])) λ x f δ _ _ → cong (search f δ) (numeral x)
