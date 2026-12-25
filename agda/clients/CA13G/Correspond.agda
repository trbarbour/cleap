{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13G, part 4. A source list as a runtime list, and the correspondence. What is
-- compared: how many ways there are, what each has decided at its end, what each costs,
-- and which of them a search returns that was cut.
module CA13G.Correspond where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies
open import Kics.Types
open import Meaning.Demand using (Natᵖ; ⊥ᵖ; zeroᵖ; sucᵖ)
open import Link.Follow
open import Link.Read using (demandᴺ)
open import CA10E.Fuel using (searched)
open import CA10E.Budgets
open import CA11E.Price
open import CA10G.Sequence using (then≅; then-final)
open import CA13G.Source
open import CA13G.Same
open import CA13G.Observe

------------------------------------------------------------------------
-- The translation. Each place has a supply of its own, as in the generated programs.

numᴸ : Supply → Num → Natᴸ
numᴸ s zeroˢ    = zeroᴸ
numᴸ s (sucˢ e) = sucᴸ (numᴸ s e)
numᴸ s (a ⁇ⁿ b) = choiceᴺ (ident s) (numᴸ (left s) a) (numᴸ (right s) b)
numᴸ s failⁿ    = failᴺ

listᴸ : Supply → Lst → Listᴸ
listᴸ s nilˢ        = nilᴸ
listᴸ s (consˢ h t) = consᴸ (numᴸ (left s) h) (listᴸ (right s) t)
listᴸ s (a ⁇ˡ b)    = choiceᴸ (ident s) (listᴸ (left s) a) (listᴸ (right s) b)
listᴸ s failˡ       = failᴸ

------------------------------------------------------------------------
-- What a source derivation decides, the latest first: read off the derivation

marksⁿ : (s : Supply) (e : Num) (p : Natᵖ) → e ⇓ⁿ p → Decisions → Decisions
marksⁿ s e        ⊥ᵖ       d       δ = δ
marksⁿ s zeroˢ    zeroᵖ    d       δ = δ
marksⁿ s (sucˢ e) (sucᵖ p) d       δ = marksⁿ s e p d δ
marksⁿ s (a ⁇ⁿ b) zeroᵖ    (inl d) δ = marksⁿ (left s) a zeroᵖ d ((ident s , false) ∷ δ)
marksⁿ s (a ⁇ⁿ b) zeroᵖ    (inr d) δ = marksⁿ (right s) b zeroᵖ d ((ident s , true) ∷ δ)
marksⁿ s (a ⁇ⁿ b) (sucᵖ p) (inl d) δ = marksⁿ (left s) a (sucᵖ p) d ((ident s , false) ∷ δ)
marksⁿ s (a ⁇ⁿ b) (sucᵖ p) (inr d) δ = marksⁿ (right s) b (sucᵖ p) d ((ident s , true) ∷ δ)

marksˡ : (s : Supply) (e : Lst) (p : Listᵖ) → e ⇓ˡ p → Decisions → Decisions
marksˡ s e           hole        d       δ = δ
marksˡ s nilˢ        nilᵖ        d       δ = δ
marksˡ s (consˢ h t) (consᵖ p q) (d , c) δ = marksˡ (right s) t q c (marksⁿ (left s) h p d δ)
marksˡ s (a ⁇ˡ b)    nilᵖ        (inl d) δ = marksˡ (left s) a nilᵖ d ((ident s , false) ∷ δ)
marksˡ s (a ⁇ˡ b)    nilᵖ        (inr d) δ = marksˡ (right s) b nilᵖ d ((ident s , true) ∷ δ)
marksˡ s (a ⁇ˡ b)    (consᵖ p q) (inl d) δ = marksˡ (left s) a (consᵖ p q) d ((ident s , false) ∷ δ)
marksˡ s (a ⁇ˡ b)    (consᵖ p q) (inr d) δ = marksˡ (right s) b (consᵖ p q) d ((ident s , true) ∷ δ)

-- Nothing that the supply may allocate has been decided.
Fresh : Supply → Decisions → Set
Fresh s δ = (i : ID) → Below s i → decided i δ ≡ nothing

private
  after : (s : Supply) (b : Bool) (s′ : Supply) (δ : Decisions) → ((i : ID) → Below s′ i → Below s i) → (Below s′ (ident s) → ⊥)
        → Fresh s δ → Fresh s′ ((ident s , b) ∷ δ)
  after s b s′ δ w n f i o = trans (decided-other i (ident s) b δ λ { refl → n o }) (f i (w i o))

  after-l : (s : Supply) (δ : Decisions) → Fresh s δ → Fresh (left s) ((ident s , false) ∷ δ)
  after-l s δ = after s false (left s) δ (λ _ → below-left s) (own-left s)
  after-r : (s : Supply) (δ : Decisions) → Fresh s δ → Fresh (right s) ((ident s , true) ∷ δ)
  after-r s δ = after s true (right s) δ (λ _ → below-right s) (own-right s)

  off : (s : Supply) (b : Bool) (δ : Decisions) (i : ID) → (Below s i → ⊥) → decided i ((ident s , b) ∷ δ) ≡ decided i δ
  off s b δ i n = decided-other i (ident s) b δ λ { refl → n (own s) }

-- A derivation decides nothing outside its supply.
outsideⁿ : (s : Supply) (e : Num) (p : Natᵖ) (d : e ⇓ⁿ p) (δ : Decisions) (i : ID) → (Below s i → ⊥) → decided i (marksⁿ s e p d δ) ≡ decided i δ
outsideⁿ s e        ⊥ᵖ       d       δ i n = refl
outsideⁿ s zeroˢ    zeroᵖ    d       δ i n = refl
outsideⁿ s (sucˢ e) (sucᵖ p) d       δ i n = outsideⁿ s e p d δ i n
outsideⁿ s (a ⁇ⁿ b) zeroᵖ    (inl d) δ i n = trans (outsideⁿ (left s) a zeroᵖ d _ i (n ∘ below-left s)) (off s false δ i n)
outsideⁿ s (a ⁇ⁿ b) zeroᵖ    (inr d) δ i n = trans (outsideⁿ (right s) b zeroᵖ d _ i (n ∘ below-right s)) (off s true δ i n)
outsideⁿ s (a ⁇ⁿ b) (sucᵖ p) (inl d) δ i n = trans (outsideⁿ (left s) a (sucᵖ p) d _ i (n ∘ below-left s)) (off s false δ i n)
outsideⁿ s (a ⁇ⁿ b) (sucᵖ p) (inr d) δ i n = trans (outsideⁿ (right s) b (sucᵖ p) d _ i (n ∘ below-right s)) (off s true δ i n)

outsideˡ : (s : Supply) (e : Lst) (p : Listᵖ) (d : e ⇓ˡ p) (δ : Decisions) (i : ID) → (Below s i → ⊥) → decided i (marksˡ s e p d δ) ≡ decided i δ
outsideˡ s e           hole        d       δ i n = refl
outsideˡ s nilˢ        nilᵖ        d       δ i n = refl
outsideˡ s (consˢ h t) (consᵖ p q) (d , c) δ i n = trans (outsideˡ (right s) t q c _ i (n ∘ below-right s)) (outsideⁿ (left s) h p d δ i (n ∘ below-left s))
outsideˡ s (a ⁇ˡ b)    nilᵖ        (inl d) δ i n = trans (outsideˡ (left s) a nilᵖ d _ i (n ∘ below-left s)) (off s false δ i n)
outsideˡ s (a ⁇ˡ b)    nilᵖ        (inr d) δ i n = trans (outsideˡ (right s) b nilᵖ d _ i (n ∘ below-right s)) (off s true δ i n)
outsideˡ s (a ⁇ˡ b)    (consᵖ p q) (inl d) δ i n = trans (outsideˡ (left s) a (consᵖ p q) d _ i (n ∘ below-left s)) (off s false δ i n)
outsideˡ s (a ⁇ˡ b)    (consᵖ p q) (inr d) δ i n = trans (outsideˡ (right s) b (consᵖ p q) d _ i (n ∘ below-right s)) (off s true δ i n)

------------------------------------------------------------------------
-- The correspondence for a demanded part

-- The ways of a tree and those of the source, and the list of decisions at the end.
record Reads (δ : Decisions) {A : Set} (x : Answer A) (S : Set) (marks : S → Decisions) : Set where
  constructor reads
  field
    source : Ways δ x ≅ S
    labels : (d : Ways δ x) → end δ x d ≡ marks (to source d)
open Reads public

private
  reads-choice : {s : Supply} {δ : Decisions} {l r : Tree ⊤} {S T : Set} {m : S ⊎ T → Decisions} → Fresh s δ
               → Reads ((ident s , false) ∷ δ) (l , tt) S (m ∘ inl) → Reads ((ident s , true) ∷ δ) (r , tt) T (m ∘ inr)
               → Reads δ (choice (ident s) l r , tt) (S ⊎ T) m
  reads-choice {s} {δ} {l} {r} {S} {T} {m} f a b = reads (turn (decided s δ) (f s (own s))) (kept (decided s δ) (f s (own s)))
    where
    turn : (n : Maybe Bool) → n ≡ nothing → DerivationC n δ s l r tt ≅ S ⊎ T
    turn nothing  e = source a ⊎≅ source b
    turn (just _) e = ⊥-elim (nothing≢just (sym e))
    kept : (n : Maybe Bool) (e : n ≡ nothing) (d : DerivationC n δ s l r tt) → finalC n δ s l r d ≡ m (to (turn n e) d)
    kept nothing  e (inl d) = labels a d
    kept nothing  e (inr d) = labels b d
    kept (just _) e d       = ⊥-elim (nothing≢just (sym e))

  reads-one : {δ : Decisions} → Reads δ (ret tt , tt) ⊤ (λ _ → δ)
  reads-one = reads (iso (λ _ → tt) (λ _ → refl) (unique tts refl) (λ _ → refl)) (λ _ → refl)

  reads-none : {δ : Decisions} {m : ⊥ → Decisions} → Reads δ (fail {A = ⊤} , tt) ⊥ m
  reads-none = reads id≅ λ ()

  -- The head, and then the tail from where the head ended.
  reads-then : {δ : Decisions} {t u : Tree ⊤} {S T : Set} {m : S → Decisions} {n : T → Decisions → Decisions}
             → Reads δ (t , tt) S m → ((d : S) → Reads (m d) (u , tt) T (λ c → n c (m d)))
             → Reads δ ((t >>=ᵀ λ _ → u) , tt) (S × T) (λ { (d , c) → n c (m d) })
  reads-then {δ} {t} {u} {S} {T} {m} {n} a b = reads
    (then≅ δ t (λ _ → u) ∘≅ iso (λ { (_ , z) → z }) (λ z → tt , z) (λ _ → refl) (λ _ → refl) ∘≅ Σ≅ (λ d → source (tail d)) ∘≅ ×≅ (source a) id≅)
    (λ p → let _ , d , q = to (then≅ δ t (λ _ → u)) p in trans (then-final δ t (λ _ → u) p) (labels (tail d) q))
    where
    tail : (d : Derivation δ t tt) → Reads (final δ t d) (u , tt) T (λ c → n c (m (to (source a) d)))
    tail d = subst (λ θ → Reads θ (u , tt) T (λ c → n c (m (to (source a) d)))) (sym (labels a d)) (b (to (source a) d))

demand-reads : (s : Supply) (e : Num) (p : Natᵖ) (δ : Decisions) → Fresh s δ → Reads δ (demandᴺ (numᴸ s e) p , tt) (e ⇓ⁿ p) (λ d → marksⁿ s e p d δ)
demand-reads s e        ⊥ᵖ       δ f = reads-one
demand-reads s zeroˢ    zeroᵖ    δ f = reads-one
demand-reads s zeroˢ    (sucᵖ p) δ f = reads-none
demand-reads s (sucˢ e) zeroᵖ    δ f = reads-none
demand-reads s (sucˢ e) (sucᵖ p) δ f = demand-reads s e p δ f
demand-reads s (a ⁇ⁿ b) zeroᵖ    δ f = reads-choice f (demand-reads (left s) a zeroᵖ _ (after-l s δ f)) (demand-reads (right s) b zeroᵖ _ (after-r s δ f))
demand-reads s (a ⁇ⁿ b) (sucᵖ p) δ f = reads-choice f (demand-reads (left s) a (sucᵖ p) _ (after-l s δ f)) (demand-reads (right s) b (sucᵖ p) _ (after-r s δ f))
demand-reads s failⁿ    zeroᵖ    δ f = reads-none
demand-reads s failⁿ    (sucᵖ p) δ f = reads-none

part-reads : (s : Supply) (e : Lst) (p : Listᵖ) (δ : Decisions) → Fresh s δ → Reads δ (demandᴸ (listᴸ s e) p , tt) (e ⇓ˡ p) (λ d → marksˡ s e p d δ)
part-reads s e           hole        δ f = reads-one
part-reads s nilˢ        nilᵖ        δ f = reads-one
part-reads s nilˢ        (consᵖ p q) δ f = reads-none
part-reads s (consˢ h t) nilᵖ        δ f = reads-none
part-reads s (consˢ h t) (consᵖ p q) δ f = reads-then {n = λ c → marksˡ (right s) t q c}
  (demand-reads (left s) h p δ λ i b → f i (below-left s b))
  λ d → part-reads (right s) t q _ λ i b → trans (outsideⁿ (left s) h p d δ i λ a → siblings s a b) (f i (below-right s b))
part-reads s (a ⁇ˡ b)    nilᵖ        δ f = reads-choice f (part-reads (left s) a nilᵖ _ (after-l s δ f)) (part-reads (right s) b nilᵖ _ (after-r s δ f))
part-reads s (a ⁇ˡ b)    (consᵖ p q) δ f = reads-choice f (part-reads (left s) a (consᵖ p q) _ (after-l s δ f)) (part-reads (right s) b (consᵖ p q) _ (after-r s δ f))
part-reads s failˡ       nilᵖ        δ f = reads-none
part-reads s failˡ       (consᵖ p q) δ f = reads-none

------------------------------------------------------------------------
-- The correspondence for an observation: the ways to an answer are the ways in which
-- the source yields the part that this answer needs, and each decides what its source
-- derivation says, in that order.

observed : {R : Set} (O : Observation R) (s : Supply) (e : Lst) (r : R) (δ : Decisions) → Fresh s δ
         → Reads δ (look O (listᴸ s e) , r) (e ⇓ˡ needs O r) (λ d → marksˡ s e (needs O r) d δ)
observed O s e r δ f = let same w k = meets O (listᴸ s e) r δ ; reads c l = part-reads s e (needs O r) δ f in
  reads (w ∘≅ c) (λ d → trans (k d) (l (to w d)))

------------------------------------------------------------------------
-- The price at run time is the cost at the source

private
  size : Decisions → Nat
  size []      = 0
  size (_ ∷ δ) = suc (size δ)

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)
  +-assoc : (x y z : Nat) → (x + y) + z ≡ x + (y + z)
  +-assoc zero    y z = refl
  +-assoc (suc x) y z = cong suc (+-assoc x y z)
  before : Nat → Nat
  before zero    = zero
  before (suc n) = n
  +-zero : (m : Nat) → m + 0 ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)
  cancel : (k m n : Nat) → m + k ≡ n + k → m ≡ n
  cancel zero    m n e = trans (sym (+-zero m)) (trans e (+-zero n))
  cancel (suc k) m n e = cancel k m n (cong before (trans (sym (+-suc m k)) (trans e (+-suc n k))))
  comm-3 : (a b k : Nat) → b + (a + k) ≡ (a + b) + k
  comm-3 zero    b k = refl
  comm-3 (suc a) b k = trans (+-suc b (a + k)) (cong suc (comm-3 a b k))

  size-final  : {A : Set} {v : A} (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → size (final δ t d) ≡ price δ t d + size δ
  size-finalC : {A : Set} {v : A} (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC m δ i l r v) → size (finalC m δ i l r d) ≡ priceC m δ i l r d + size δ
  size-final δ (ret _)        d = refl
  size-final δ (choice i l r) d = size-finalC (decided i δ) δ i l r d
  size-finalC (just false) δ i l r d       = size-final δ l d
  size-finalC (just true)  δ i l r d       = size-final δ r d
  size-finalC nothing      δ i l r (inl d) = trans (size-final _ l d) (+-suc (price _ l d) (size δ))
  size-finalC nothing      δ i l r (inr d) = trans (size-final _ r d) (+-suc (price _ r d) (size δ))

  sizeⁿ : (s : Supply) (e : Num) (p : Natᵖ) (d : e ⇓ⁿ p) (δ : Decisions) → size (marksⁿ s e p d δ) ≡ costⁿ e p d + size δ
  sizeⁿ s zeroˢ    ⊥ᵖ       d       δ = refl
  sizeⁿ s (sucˢ _) ⊥ᵖ       d       δ = refl
  sizeⁿ s (_ ⁇ⁿ _) ⊥ᵖ       d       δ = refl
  sizeⁿ s failⁿ    ⊥ᵖ       d       δ = refl
  sizeⁿ s zeroˢ    zeroᵖ    d       δ = refl
  sizeⁿ s (sucˢ e) (sucᵖ p) d       δ = sizeⁿ s e p d δ
  sizeⁿ s (a ⁇ⁿ b) zeroᵖ    (inl d) δ = trans (sizeⁿ (left s) a zeroᵖ d _) (+-suc (costⁿ a zeroᵖ d) (size δ))
  sizeⁿ s (a ⁇ⁿ b) zeroᵖ    (inr d) δ = trans (sizeⁿ (right s) b zeroᵖ d _) (+-suc (costⁿ b zeroᵖ d) (size δ))
  sizeⁿ s (a ⁇ⁿ b) (sucᵖ p) (inl d) δ = trans (sizeⁿ (left s) a (sucᵖ p) d _) (+-suc (costⁿ a (sucᵖ p) d) (size δ))
  sizeⁿ s (a ⁇ⁿ b) (sucᵖ p) (inr d) δ = trans (sizeⁿ (right s) b (sucᵖ p) d _) (+-suc (costⁿ b (sucᵖ p) d) (size δ))

  sizeˡ : (s : Supply) (e : Lst) (p : Listᵖ) (d : e ⇓ˡ p) (δ : Decisions) → size (marksˡ s e p d δ) ≡ costˡ e p d + size δ
  sizeˡ s nilˢ        hole        d       δ = refl
  sizeˡ s (consˢ _ _) hole        d       δ = refl
  sizeˡ s (_ ⁇ˡ _)    hole        d       δ = refl
  sizeˡ s failˡ       hole        d       δ = refl
  sizeˡ s nilˢ        nilᵖ        d       δ = refl
  sizeˡ s (consˢ h t) (consᵖ p q) (d , c) δ = trans (sizeˡ (right s) t q c _)
    (trans (cong (costˡ t q c +_) (sizeⁿ (left s) h p d δ)) (comm-3 (costⁿ h p d) (costˡ t q c) (size δ)))
  sizeˡ s (a ⁇ˡ b)    nilᵖ        (inl d) δ = trans (sizeˡ (left s) a nilᵖ d _) (+-suc (costˡ a nilᵖ d) (size δ))
  sizeˡ s (a ⁇ˡ b)    nilᵖ        (inr d) δ = trans (sizeˡ (right s) b nilᵖ d _) (+-suc (costˡ b nilᵖ d) (size δ))
  sizeˡ s (a ⁇ˡ b)    (consᵖ p q) (inl d) δ = trans (sizeˡ (left s) a (consᵖ p q) d _) (+-suc (costˡ a (consᵖ p q) d) (size δ))
  sizeˡ s (a ⁇ˡ b)    (consᵖ p q) (inr d) δ = trans (sizeˡ (right s) b (consᵖ p q) d _) (+-suc (costˡ b (consᵖ p q) d) (size δ))

observed-price : {R : Set} (O : Observation R) (s : Supply) (e : Lst) (r : R) (δ : Decisions) (f : Fresh s δ) (d : Derivation δ (look O (listᴸ s e)) r)
               → price δ (look O (listᴸ s e)) d ≡ costˡ e (needs O r) (to (source (observed O s e r δ f)) d)
observed-price O s e r δ f d = cancel (size δ) _ _ (trans (sym (size-final δ (look O (listᴸ s e)) d))
  (trans (cong size (labels (observed O s e r δ f) d)) (sizeˡ s e (needs O r) _ δ)))

------------------------------------------------------------------------
-- Whole programs, and searches with fuel

module Program {R : Set} (O : Observation R) (e : Lst) where

  program : Tree R
  program = look O (listᴸ [] e)

  private
    at-start : (r : R) → Reads [] (program , r) (e ⇓ˡ needs O r) (λ d → marksˡ [] e (needs O r) d [])
    at-start r = observed O [] e r [] λ _ _ → refl

  -- One to one, so equal answers count as often as there are ways to them.
  ways≅ : (r : R) → Derivation [] program r ≅ (e ⇓ˡ needs O r)
  ways≅ r = source (at-start r)

  decided-as : (r : R) (d : Derivation [] program r) → final [] program d ≡ marksˡ [] e (needs O r) (to (ways≅ r) d) []
  decided-as r = labels (at-start r)

  -- A search with fuel `f`, exhausted or cut, returns the source derivations that cost
  -- at most `f`, each at one position, and nothing else.
  returned : Provider (λ r → e ⇓ˡ needs O r)
  returned = renamed (searched [] program) ways≅

  returned-priced : Priced returned (λ r → costˡ e (needs O r))
  returned-priced = record
    { pays = λ f {r} x → subst (_≤ f) (observed-price O [] e r [] _ _) (paid f [] program x)
    ; buys = λ f {r} d p → let x , h = bought f [] program (from (ways≅ r) d) (subst (_≤ f) (sym (there r d)) p) in
        x , trans (cong (to (ways≅ r)) h) (to-from (ways≅ r) d)
    }
    where
    there : (r : R) (d : e ⇓ˡ needs O r) → price [] program (from (ways≅ r) d) ≡ costˡ e (needs O r) d
    there r d = trans (observed-price O [] e r [] _ _) (cong (costˡ e (needs O r)) (to-from (ways≅ r) d))

  within-fuel : (f : Nat) (r : R) → r ∈ answers (search f [] program) ≅ Σ (e ⇓ˡ needs O r) λ d → costˡ e (needs O r) d ≤ f
  within-fuel f r = admitted returned-priced f

  -- And all of them, when the search says that it is exhausted. A cut says only that
  -- some choice was left open, not that an answer is missing.
  finished : (f : Nat) (r : R) → Exhausted (status (search f [] program)) → r ∈ answers (search f [] program) ≅ (e ⇓ˡ needs O r)
  finished f r h = exact f [] program h ∘≅ ways≅ r
