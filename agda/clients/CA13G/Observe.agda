{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13G, part 3. The lists at run time, over the landed trees, and the observers.
-- `meets` of each observation says: it gives the answer `r` in the ways in which the
-- list has the part that `Source` names for `r`, and in no others. That holds for
-- every list, also one whose identities repeat, and from any earlier decisions.
module CA13G.Observe where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (Natᵖ; ⊥ᵖ; zeroᵖ; sucᵖ; wholeᴺ)
open import Link.Follow using (nothing≢just)
open import Link.Read using (demandᴺ)
open import CA10G.Sequence using (then≅)
open import CA13G.Source
open import CA13G.Same

------------------------------------------------------------------------
-- A list is a value. Its head is a generated number, unevaluated, and so is its tail.

data Listᴸ : Set where
  nilᴸ    : Listᴸ
  consᴸ   : Natᴸ → Listᴸ → Listᴸ
  choiceᴸ : ID → Listᴸ → Listᴸ → Listᴸ
  failᴸ   : Listᴸ

-- Ask for a part, and for no more. The head is asked first, by the landed demand.
demandᴸ : Listᴸ → Listᵖ → Tree ⊤
demandᴸ _               hole        = ret tt
demandᴸ nilᴸ            nilᵖ        = ret tt
demandᴸ nilᴸ            (consᵖ p q) = fail
demandᴸ (consᴸ h t)     nilᵖ        = fail
demandᴸ (consᴸ h t)     (consᵖ p q) = demandᴺ h p >>=ᵀ λ _ → demandᴸ t q
demandᴸ (choiceᴸ i l r) nilᵖ        = choice i (demandᴸ l nilᵖ) (demandᴸ r nilᵖ)
demandᴸ (choiceᴸ i l r) (consᵖ p q) = choice i (demandᴸ l (consᵖ p q)) (demandᴸ r (consᵖ p q))
demandᴸ failᴸ           nilᵖ        = fail
demandᴸ failᴸ           (consᵖ p q) = fail

-- What an observation is here: a runtime observer and ONE part for each answer.
record Observation (R : Set) : Set where
  field
    look   : Listᴸ → Tree R
    needs  : R → Listᵖ
    equals : Discrete R
    meets  : (t : Listᴸ) (r : R) (δ : Decisions) → δ ⊢ (look t , r) ≋ (demandᴸ t (needs r) , tt)
open Observation public

------------------------------------------------------------------------
-- A number read to its end

private
  before : Nat → Nat
  before zero    = zero
  before (suc n) = n
  Zero : Nat → Set
  Zero zero    = ⊤
  Zero (suc _) = ⊥

whole-number : (h : Natᴸ) (n : Nat) (δ : Decisions) → δ ⊢ (observeNat h , n) ≋ (demandᴺ h (wholeᴺ n) , tt)
whole-number zeroᴸ           zero    δ = same-ret (yes-yes _≟_ tts)
whole-number zeroᴸ           (suc n) δ = same-none (λ e → subst Zero e tt) (λ ())
whole-number (sucᴸ h)        zero    δ = same-none (then-none δ (observeNat h) _ λ _ _ e → subst Zero (sym e) tt) (λ ())
whole-number (sucᴸ h)        (suc n) δ = same-map _≟_ _≟_ (λ _ → cong before) (whole-number h n) δ
whole-number (choiceᴺ i l r) zero    δ = same-choice (whole-number l zero) (whole-number r zero) δ
whole-number (choiceᴺ i l r) (suc n) δ = same-choice (whole-number l (suc n)) (whole-number r (suc n)) δ
whole-number failᴺ           zero    δ = same-none (λ ()) (λ ())
whole-number failᴺ           (suc n) δ = same-none (λ ()) (λ ())

-- A cell of which the head is read first and then something of the tail.
module _ {B R : Set} {h : Natᴸ} {t : Listᴸ} {rest : Tree B} {f : Nat → B → R} (dᴮ : Discrete B) (dᴿ : Discrete R)
  (inj : (x : Nat) (b : B) (y : Nat) (c : B) → f x b ≡ f y c → (x ≡ y) × (b ≡ c)) where

  cell-exact : (x : Nat) (b : B) (q : Listᵖ) → ((δ : Decisions) → δ ⊢ (rest , b) ≋ (demandᴸ t q , tt)) → (δ : Decisions)
             → δ ⊢ ((observeNat h >>=ᵀ λ x → rest >>=ᵀ λ b → ret (f x b)) , f x b) ≋ (demandᴸ (consᴸ h t) (consᵖ (wholeᴺ x) q) , tt)
  cell-exact x b q s = same-then _≟_ (whole-number h x) other-head (same-map dᴮ dᴿ (λ c e → snd (inj x c x b e)) s)
    where
    other-head : (δ : Decisions) (y : Nat) → Derivation δ (rest >>=ᵀ λ b → ret (f y b)) (f x b) → y ≡ x
    other-head δ y p with y ≟ x
    ... | yes e = e
    ... | no n  = ⊥-elim (then-none δ rest _ (λ _ c e → n (fst (inj y c x b e))) p)

------------------------------------------------------------------------
-- Which constructor

shapes : Discrete Shape
shapes empty empty = yes refl
shapes empty cell  = no λ e → subst (λ { empty → ⊤ ; cell → ⊥ }) e tt
shapes cell  empty = no λ e → subst (λ { empty → ⊥ ; cell → ⊤ }) e tt
shapes cell  cell  = yes refl

constructorᴸ : Listᴸ → Tree Shape
constructorᴸ nilᴸ            = ret empty
constructorᴸ (consᴸ _ _)     = ret cell
constructorᴸ (choiceᴸ i l r) = choice i (constructorᴸ l) (constructorᴸ r)
constructorᴸ failᴸ           = fail

private
  constructor-exact : (t : Listᴸ) (r : Shape) (δ : Decisions) → δ ⊢ (constructorᴸ t , r) ≋ (demandᴸ t (constructorᵖ r) , tt)
  constructor-exact nilᴸ            empty δ = same-ret (yes-yes shapes tts)
  constructor-exact nilᴸ            cell  δ = same-none (λ e → subst (λ { empty → ⊤ ; cell → ⊥ }) e tt) (λ ())
  constructor-exact (consᴸ h t)     empty δ = same-none (λ e → subst (λ { empty → ⊥ ; cell → ⊤ }) e tt) (λ ())
  constructor-exact (consᴸ h t)     cell  δ = same-ret (yes-yes shapes tts)
  constructor-exact (choiceᴸ i l r) empty δ = same-choice (constructor-exact l empty) (constructor-exact r empty) δ
  constructor-exact (choiceᴸ i l r) cell  δ = same-choice (constructor-exact l cell) (constructor-exact r cell) δ
  constructor-exact failᴸ           empty δ = same-none (λ ()) (λ ())
  constructor-exact failᴸ           cell  δ = same-none (λ ()) (λ ())

constructor-of : Observation Shape
constructor-of = record { look = constructorᴸ ; needs = constructorᵖ ; equals = shapes ; meets = constructor-exact }

------------------------------------------------------------------------
-- The first element

maybes : {A : Set} → Discrete A → Discrete (Maybe A)
maybes d nothing  nothing  = yes refl
maybes d nothing  (just _) = no nothing≢just
maybes d (just _) nothing  = no λ e → nothing≢just (sym e)
maybes d (just a) (just b) with d a b
... | yes e = yes (cong just e)
... | no n  = no λ e → n (cong (λ { nothing → a ; (just x) → x }) e)

firstᴸ : Listᴸ → Tree (Maybe Nat)
firstᴸ nilᴸ            = ret nothing
firstᴸ (consᴸ h _)     = observeNat h >>=ᵀ λ x → ret (just x)
firstᴸ (choiceᴸ i l r) = choice i (firstᴸ l) (firstᴸ r)
firstᴸ failᴸ           = fail

private
  from-just : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  from-just {a = a} = cong λ { nothing → a ; (just x) → x }

  first-exact : (t : Listᴸ) (r : Maybe Nat) (δ : Decisions) → δ ⊢ (firstᴸ t , r) ≋ (demandᴸ t (firstᵖ r) , tt)
  first-exact nilᴸ            nothing  δ = same-ret (yes-yes (maybes _≟_) tts)
  first-exact nilᴸ            (just x) δ = same-none nothing≢just (λ ())
  first-exact (consᴸ h t)     nothing  δ = same-none (then-none δ (observeNat h) _ λ _ _ e → nothing≢just (sym e)) (λ ())
  first-exact (consᴸ h t)     (just x) δ = same-then _≟_ {k = λ x → ret (just x)} {m = ret tt} (whole-number h x) (λ _ _ → from-just) (λ δ → same-ret (yes-yes (maybes _≟_) tts)) δ
  first-exact (choiceᴸ i l r) nothing  δ = same-choice (first-exact l nothing) (first-exact r nothing) δ
  first-exact (choiceᴸ i l r) (just x) δ = same-choice (first-exact l (just x)) (first-exact r (just x)) δ
  first-exact failᴸ           nothing  δ = same-none (λ ()) (λ ())
  first-exact failᴸ           (just x) δ = same-none (λ ()) (λ ())

first-of : Observation (Maybe Nat)
first-of = record { look = firstᴸ ; needs = firstᵖ ; equals = maybes _≟_ ; meets = first-exact }

------------------------------------------------------------------------
-- The first `n` elements

pairs : {A B : Set} → Discrete A → Discrete B → Discrete (A × B)
pairs d e (a , b) (a′ , b′) with d a a′ | e b b′
... | yes p | yes q = yes (put p q)
  where
  put : a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
  put refl refl = refl
... | no n  | _     = no λ q → n (cong fst q)
... | yes _ | no n  = no λ q → n (cong snd q)

up-to : (n : Nat) → Discrete (UpTo n)
up-to zero    = tts
up-to (suc n) = maybes (pairs _≟_ (up-to n))

prefixᴸ : (n : Nat) → Listᴸ → Tree (UpTo n)
prefixᴸ zero    _               = ret tt
prefixᴸ (suc n) nilᴸ            = ret nothing
prefixᴸ (suc n) (consᴸ h t)     = observeNat h >>=ᵀ λ x → prefixᴸ n t >>=ᵀ λ r → ret (just (x , r))
prefixᴸ (suc n) (choiceᴸ i l r) = choice i (prefixᴸ (suc n) l) (prefixᴸ (suc n) r)
prefixᴸ (suc n) failᴸ           = fail

private
  just-pair : {A : Set} (x : Nat) (b : A) (y : Nat) (c : A) → _≡_ {A = Maybe (Nat × A)} (just (x , b)) (just (y , c)) → (x ≡ y) × (b ≡ c)
  just-pair x b y c e = cong fst (from-just e) , cong snd (from-just e)

  prefix-exact : (n : Nat) (t : Listᴸ) (r : UpTo n) (δ : Decisions) → δ ⊢ (prefixᴸ n t , r) ≋ (demandᴸ t (prefixᵖ n r) , tt)
  prefix-exact zero    t               r              δ = same-refl
  prefix-exact (suc n) nilᴸ            nothing        δ = same-ret (yes-yes (up-to (suc n)) tts)
  prefix-exact (suc n) nilᴸ            (just _)       δ = same-none nothing≢just (λ ())
  prefix-exact (suc n) (consᴸ h t)     nothing        δ = same-none
    (then-none δ (observeNat h) _ λ δ _ → then-none δ (prefixᴸ n t) _ λ _ _ e → nothing≢just (sym e)) (λ ())
  prefix-exact (suc n) (consᴸ h t)     (just (x , r)) δ = cell-exact (up-to n) (up-to (suc n)) just-pair x r (prefixᵖ n r) (prefix-exact n t r) δ
  prefix-exact (suc n) (choiceᴸ i l r) nothing        δ = same-choice (prefix-exact (suc n) l nothing) (prefix-exact (suc n) r nothing) δ
  prefix-exact (suc n) (choiceᴸ i l r) (just x)       δ = same-choice (prefix-exact (suc n) l (just x)) (prefix-exact (suc n) r (just x)) δ
  prefix-exact (suc n) failᴸ           nothing        δ = same-none (λ ()) (λ ())
  prefix-exact (suc n) failᴸ           (just x)       δ = same-none (λ ()) (λ ())

prefix-of : (n : Nat) → Observation (UpTo n)
prefix-of n = record { look = prefixᴸ n ; needs = prefixᵖ n ; equals = up-to n ; meets = prefix-exact n }

------------------------------------------------------------------------
-- All of it

lists : {A : Set} → Discrete A → Discrete (List A)
lists d []       []       = yes refl
lists d []       (_ ∷ _)  = no λ e → subst (λ { [] → ⊤ ; (_ ∷ _) → ⊥ }) e tt
lists d (_ ∷ _)  []       = no λ e → subst (λ { [] → ⊥ ; (_ ∷ _) → ⊤ }) e tt
lists d (x ∷ xs) (y ∷ ys) with d x y | lists d xs ys
... | yes p | yes q = yes (put p q)
  where
  put : x ≡ y → xs ≡ ys → (x ∷ xs) ≡ (y ∷ ys)
  put refl refl = refl
... | no n  | _     = no λ e → n (cong (λ { [] → x ; (z ∷ _) → z }) e)
... | yes _ | no n  = no λ e → n (cong (λ { [] → xs ; (_ ∷ zs) → zs }) e)

allᴸ : Listᴸ → Tree (List Nat)
allᴸ nilᴸ            = ret []
allᴸ (consᴸ h t)     = observeNat h >>=ᵀ λ x → allᴸ t >>=ᵀ λ xs → ret (x ∷ xs)
allᴸ (choiceᴸ i l r) = choice i (allᴸ l) (allᴸ r)
allᴸ failᴸ           = fail

private
  nil≢cons : {A : Set} {x : A} {xs : List A} → [] ≡ x ∷ xs → ⊥
  nil≢cons e = subst (λ { [] → ⊤ ; (_ ∷ _) → ⊥ }) e tt

  cons-pair : (x : Nat) (xs : List Nat) (y : Nat) (ys : List Nat) → x ∷ xs ≡ y ∷ ys → (x ≡ y) × (xs ≡ ys)
  cons-pair x xs y ys e = cong (λ { [] → x ; (z ∷ _) → z }) e , cong (λ { [] → xs ; (_ ∷ zs) → zs }) e

  all-exact : (t : Listᴸ) (r : List Nat) (δ : Decisions) → δ ⊢ (allᴸ t , r) ≋ (demandᴸ t (total r) , tt)
  all-exact nilᴸ            []       δ = same-ret (yes-yes (lists _≟_) tts)
  all-exact nilᴸ            (_ ∷ _)  δ = same-none nil≢cons (λ ())
  all-exact (consᴸ h t)     []       δ = same-none
    (then-none δ (observeNat h) _ λ δ _ → then-none δ (allᴸ t) _ λ _ _ e → nil≢cons (sym e)) (λ ())
  all-exact (consᴸ h t)     (x ∷ xs) δ = cell-exact (lists _≟_) (lists _≟_) cons-pair x xs (total xs) (all-exact t xs) δ
  all-exact (choiceᴸ i l r) []       δ = same-choice (all-exact l []) (all-exact r []) δ
  all-exact (choiceᴸ i l r) (x ∷ xs) δ = same-choice (all-exact l (x ∷ xs)) (all-exact r (x ∷ xs)) δ
  all-exact failᴸ           []       δ = same-none (λ ()) (λ ())
  all-exact failᴸ           (_ ∷ _)  δ = same-none (λ ()) (λ ())

all-of : Observation (List Nat)
all-of = record { look = allᴸ ; needs = total ; equals = lists _≟_ ; meets = all-exact }

------------------------------------------------------------------------
-- No other part would do. `least` of a part has it, and fails wherever the part has a
-- hole. So two parts that the same lists have are one part.

private
  leastⁿ : Natᵖ → Natᴸ
  leastⁿ ⊥ᵖ       = failᴺ
  leastⁿ zeroᵖ    = zeroᴸ
  leastⁿ (sucᵖ p) = sucᴸ (leastⁿ p)

  has-itselfⁿ : (p : Natᵖ) → demandᴺ (leastⁿ p) p ≡ ret tt
  has-itselfⁿ ⊥ᵖ       = refl
  has-itselfⁿ zeroᵖ    = refl
  has-itselfⁿ (sucᵖ p) = has-itselfⁿ p

  eachⁿ : (p q : Natᵖ) {δ θ : Decisions} → Derivation δ (demandᴺ (leastⁿ p) q) tt → Derivation θ (demandᴺ (leastⁿ q) p) tt → p ≡ q
  eachⁿ ⊥ᵖ       ⊥ᵖ       a  b  = refl
  eachⁿ ⊥ᵖ       zeroᵖ    () b
  eachⁿ ⊥ᵖ       (sucᵖ q) () b
  eachⁿ zeroᵖ    ⊥ᵖ       a  ()
  eachⁿ zeroᵖ    zeroᵖ    a  b  = refl
  eachⁿ zeroᵖ    (sucᵖ q) () b
  eachⁿ (sucᵖ p) ⊥ᵖ       a  ()
  eachⁿ (sucᵖ p) zeroᵖ    () b
  eachⁿ (sucᵖ p) (sucᵖ q) a  b  = cong sucᵖ (eachⁿ p q a b)

least : Listᵖ → Listᴸ
least hole        = failᴸ
least nilᵖ        = nilᴸ
least (consᵖ p q) = consᴸ (leastⁿ p) (least q)

has-itself : (p : Listᵖ) → demandᴸ (least p) p ≡ ret tt
has-itself hole        = refl
has-itself nilᵖ        = refl
has-itself (consᵖ p q) = trans (cong (_>>=ᵀ λ _ → demandᴸ (least q) q) (has-itselfⁿ p)) (has-itself q)

private
  each-other : (p q : Listᵖ) {δ θ : Decisions} → Derivation δ (demandᴸ (least p) q) tt → Derivation θ (demandᴸ (least q) p) tt → p ≡ q
  each-other hole        hole        a  b  = refl
  each-other hole        nilᵖ        () b
  each-other hole        (consᵖ _ _) () b
  each-other nilᵖ        hole        a  ()
  each-other nilᵖ        nilᵖ        a  b  = refl
  each-other nilᵖ        (consᵖ _ _) () b
  each-other (consᵖ _ _) hole        a  ()
  each-other (consᵖ _ _) nilᵖ        () b
  each-other (consᵖ x p) (consᵖ y q) {δ} {θ} a b =
    let _ , a₁ , a₂ = to (then≅ δ (demandᴺ (leastⁿ x) y) _) a ; _ , b₁ , b₂ = to (then≅ θ (demandᴺ (leastⁿ y) x) _) b in
    put (eachⁿ x y a₁ b₁) (each-other p q a₂ b₂)
    where
    put : {x y : Natᵖ} {p q : Listᵖ} → x ≡ y → p ≡ q → consᵖ x p ≡ consᵖ y q
    put refl refl = refl

only-part : {R : Set} (O : Observation R) (r : R) (q : Listᵖ) → ((t : Listᴸ) → Derivation [] (look O t) r → Derivation [] (demandᴸ t q) tt)
          → ((t : Listᴸ) → Derivation [] (demandᴸ t q) tt → Derivation [] (look O t) r) → needs O r ≡ q
only-part O r q f g = each-other (needs O r) q
  (f _ (from (ways (meets O _ r [])) (itself (needs O r)))) (to (ways (meets O _ r [])) (g _ (itself q)))
  where
  itself : (p : Listᵖ) → Derivation [] (demandᴸ (least p) p) tt
  itself p = subst (λ u → Derivation [] u tt) (sym (has-itself p)) refl
