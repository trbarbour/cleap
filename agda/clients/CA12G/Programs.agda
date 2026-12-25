{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12G, part 4. The programs of the controls. Everything lifted here is made by
-- the unchanged generator. The pairs are certified, as today. The matches are lifted
-- only, since `certify` refuses them (test/refused/MatchOnPair.agda), and their source
-- side is a term of the local extension, written by hand below.
module CA12G.Programs where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Supplies using (sides)
open import Kics.Examples hiding (one; twice)
open import Link.Certify hiding (empty)
open import Link.Derive using (derive)
open import Link.Translate
open import Link.Places
open import Link.Read using (Lifted; Envᴸ; valueᴸ)
open import Meaning.Demand hiding (Env)
open import Coverage using (known)
open import CA11G.Boundary using (choose; chooseᴸ)
open import CA12G.Source
open import CA12G.Pair

------------------------------------------------------------------------
-- Bodies: one that reads neither field, each of the two alone, both, one field twice

neither onlyFirst onlySecond : Pair → Nat
neither    (pair a b) = 1
onlyFirst  (pair a b) = a
onlySecond (pair a b) = b

swapped firstTwice : Pair → Pair
swapped    (pair a b) = pair b a
firstTwice (pair a b) = pair a a

unquoteDecl neitherᴸ = liftFun Γ₂ (quote neither) neitherᴸ
unquoteDecl onlyFirstᴸ = liftFun Γ₂ (quote onlyFirst) onlyFirstᴸ
unquoteDecl onlySecondᴸ = liftFun Γ₂ (quote onlySecond) onlySecondᴸ
unquoteDecl swappedᴸ = liftFun Γ₂ (quote swapped) swappedᴸ
unquoteDecl firstTwiceᴸ = liftFun Γ₂ (quote firstTwice) firstTwiceᴸ

------------------------------------------------------------------------
-- Pairs: failure before the pair, a constructed pair whose fields fail, a choice of
-- pairs, and a pair of independent choices. The vocabulary has a failing number only,
-- so the failing pair comes from a match on that.

guarded : Nat → Pair
guarded zero    = pair 0 0
guarded (suc n) = pair n n

noPair hollow twoPairs twoFields halfHollow : Pair
noPair     = guarded failure
hollow     = pair failure failure
twoPairs   = pair 0 1 ⁇ pair 2 3
twoFields  = pair coin (fresh coin)
halfHollow = pair coin failure

unquoteDecl guardedᴸ guardedᴱ R-guarded = certify links (quote guarded) guardedᴸ guardedᴱ R-guarded
unquoteDecl noPairᴸ noPairᴱ R-noPair = certify R-guarded (quote noPair) noPairᴸ noPairᴱ R-noPair
unquoteDecl hollowᴸ hollowᴱ R-hollow = certify R-noPair (quote hollow) hollowᴸ hollowᴱ R-hollow
unquoteDecl twoPairsᴸ twoPairsᴱ R-twoPairs = certify R-hollow (quote twoPairs) twoPairsᴸ twoPairsᴱ R-twoPairs
unquoteDecl twoFieldsᴸ twoFieldsᴱ R-twoFields = certify R-twoPairs (quote twoFields) twoFieldsᴸ twoFieldsᴱ R-twoFields
unquoteDecl halfHollowᴸ halfHollowᴱ R-halfHollow = certify R-twoFields (quote halfHollow) halfHollowᴸ halfHollowᴱ R-halfHollow

registered : Registry
registered = R-halfHollow

guardedᵗ : TranslatesFor registered guarded
guardedᵗ s = rec⁺ s (λ s n _ → guardedᴸ s n) here (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → pair⁺ s (zero⁺ _) (zero⁺ _))
  (λ s → inᵗ (λ { i (inl ()) ; i (inr ()) }) (pairᵗ (λ _ → refl) (varᵗ (there here) λ _ → refl) (varᵗ (there here) λ _ → refl) λ i ()))
  (λ s i ()) (λ s i _ ())
noPairᵗ : TranslatesFor registered noPair
noPairᵗ = derive ((quote guardedᴱ , quote guardedᵗ) ∷ known) registered noPair
hollowᵗ : TranslatesFor registered hollow
hollowᵗ = derive known registered hollow
twoPairsᵗ : TranslatesFor registered twoPairs
twoPairsᵗ = derive known registered twoPairs
twoFieldsᵗ : TranslatesFor registered twoFields
twoFieldsᵗ = derive known registered twoFields
halfHollowᵗ : TranslatesFor registered halfHollow
halfHollowᵗ = derive known registered halfHollow

------------------------------------------------------------------------
-- The source terms of the bodies. `a` is bound first, and so it is the older variable.

a′ b′ : {Γ : Ctx} → Exp (Γ ▸ nat ▸ nat) nat
a′ = var (there here)
b′ = var here

neitherᴮ onlyFirstᴮ onlySecondᴮ chooseᴮ : {Γ : Ctx} → Exp (Γ ▸ nat ▸ nat) nat
neitherᴮ    = sucᵉ zeroᵉ
onlyFirstᴮ  = a′
onlySecondᴮ = b′
chooseᴮ     = a′ ⁇ᵉ b′

swappedᴮ firstTwiceᴮ : {Γ : Ctx} → Exp (Γ ▸ nat ▸ nat) (nat ⊗ nat)
swappedᴮ    = pairᵉ b′ a′
firstTwiceᴮ = pairᵉ a′ a′

-- The rule at the places in the supply where the generator puts the parts of a call:
-- the function at the left, its arguments at the right, the first of them at the left
-- of that, and there, since the argument is a call too, its function at the left.
at-call : {Γ : Ctx} {τ : Ty} {e : Exp Γ (nat ⊗ nat)} {b : Exp (Γ ▸ nat ▸ nat) τ} (s : Supply) {G : Pairᴸ → Envᴸ Γ → Lifted τ} {g : Envᴸ Γ → Pairᴸ} {h : Envᴸ (Γ ▸ nat ▸ nat) → Lifted τ}
        → Unfoldsᴾ G h → Tr Γ (nat ⊗ nat) e g (below (left (left (right s)))) → Tr (Γ ▸ nat ▸ nat) τ b h (below (left s))
        → Trᴾ (e of-pair b) (λ γ → G (g γ) γ) (below (left (left (right s)))) (below (left s))
at-call s u t tb = record { calls = λ _ → refl ; unfolds = u ; scrutineeᵗ = t ; bodyᵗ = tb ; apart = λ i x y → sides [] (false ∷ false ∷ []) s i y x }

-- The premises on the generated functions are their equations, by `refl`.
neither-unfolds : {Γ : Ctx} (s : Supply) → Unfoldsᴾ {Γ} {nat} (λ t _ → neitherᴸ s t) (λ _ → sucᴸ zeroᴸ)
neither-unfolds s = record { at-pair = λ _ _ _ → refl ; at-choice = λ _ _ _ _ → refl ; at-fail = λ _ → refl }
onlyFirst-unfolds : {Γ : Ctx} (s : Supply) → Unfoldsᴾ {Γ} {nat} (λ t _ → onlyFirstᴸ s t) (valueᴸ (there here))
onlyFirst-unfolds s = record { at-pair = λ _ _ _ → refl ; at-choice = λ _ _ _ _ → refl ; at-fail = λ _ → refl }
onlySecond-unfolds : {Γ : Ctx} (s : Supply) → Unfoldsᴾ {Γ} {nat} (λ t _ → onlySecondᴸ s t) (valueᴸ here)
onlySecond-unfolds s = record { at-pair = λ _ _ _ → refl ; at-choice = λ _ _ _ _ → refl ; at-fail = λ _ → refl }
choose-unfolds : {Γ : Ctx} (s : Supply) → Unfoldsᴾ {Γ} {nat} (λ t _ → chooseᴸ s t) (λ { ((_ , a) , b) → choiceᴺ (ident s) a b })
choose-unfolds s = record { at-pair = λ _ _ _ → refl ; at-choice = λ _ _ _ _ → refl ; at-fail = λ _ → refl }
swapped-unfolds : {Γ : Ctx} (s : Supply) → Unfoldsᴾ {Γ} {nat ⊗ nat} (λ t _ → swappedᴸ s t) (λ { ((_ , a) , b) → pairᴸ b a })
swapped-unfolds s = record { at-pair = λ _ _ _ → refl ; at-choice = λ _ _ _ _ → refl ; at-fail = λ _ → refl }
firstTwice-unfolds : {Γ : Ctx} (s : Supply) → Unfoldsᴾ {Γ} {nat ⊗ nat} (λ t _ → firstTwiceᴸ s t) (λ { ((_ , a) , b) → pairᴸ a a })
firstTwice-unfolds s = record { at-pair = λ _ _ _ → refl ; at-choice = λ _ _ _ _ → refl ; at-fail = λ _ → refl }

module _ {Γ : Ctx} (s : Supply) where
  neitherᵇ : Tr (Γ ▸ nat ▸ nat) nat neitherᴮ (λ _ → sucᴸ zeroᴸ) (below s)
  neitherᵇ = suc⁺ s (zero⁺ (left s))
  onlyFirstᵇ : Tr (Γ ▸ nat ▸ nat) nat onlyFirstᴮ (valueᴸ (there here)) (below s)
  onlyFirstᵇ = var⁺ s (there here)
  onlySecondᵇ : Tr (Γ ▸ nat ▸ nat) nat onlySecondᴮ (valueᴸ here) (below s)
  onlySecondᵇ = var⁺ s here
  chooseᵇ : Tr (Γ ▸ nat ▸ nat) nat chooseᴮ (λ { ((_ , a) , b) → choiceᴺ (ident s) a b }) (below s)
  chooseᵇ = choice⁺ s (var⁺ (left s) (there here)) (var⁺ (right s) here)
  swappedᵇ : Tr (Γ ▸ nat ▸ nat) (nat ⊗ nat) swappedᴮ (λ { ((_ , a) , b) → pairᴸ b a }) (below s)
  swappedᵇ = pair⁺ s (var⁺ _ here) (var⁺ _ (there here))
  firstTwiceᵇ : Tr (Γ ▸ nat ▸ nat) (nat ⊗ nat) firstTwiceᴮ (λ { ((_ , a) , b) → pairᴸ a a }) (below s)
  firstTwiceᵇ = pair⁺ s (var⁺ _ (there here)) (var⁺ _ (there here))

------------------------------------------------------------------------
-- Whole programs, each one body applied to one pair, also lifted by the generator

private
  with-matches : Env
  with-matches = record (envOf registered) { functions =
      (quote neither , quote neitherᴸ) ∷ (quote onlyFirst , quote onlyFirstᴸ) ∷ (quote onlySecond , quote onlySecondᴸ)
    ∷ (quote choose , quote chooseᴸ) ∷ (quote swapped , quote swappedᴸ) ∷ (quote firstTwice , quote firstTwiceᴸ)
    ∷ Kics.Lift.Env.functions (envOf registered) }

neitherOfNo neitherOfHollow neitherOfTwo neitherOfFields firstOfHollow firstOfHalf secondOfHalf firstOfTwo chooseOfTwo chooseOfFields : Nat
neitherOfNo     = neither noPair
neitherOfHollow = neither hollow
neitherOfTwo    = neither twoPairs
neitherOfFields = neither twoFields
firstOfHollow   = onlyFirst hollow
firstOfHalf     = onlyFirst halfHollow
secondOfHalf    = onlySecond halfHollow
firstOfTwo      = onlyFirst twoPairs
chooseOfTwo     = choose twoPairs
chooseOfFields  = choose twoFields

swappedFields twiceOfFields twiceOfHalf : Pair
swappedFields = swapped twoFields
twiceOfFields = firstTwice twoFields
twiceOfHalf   = firstTwice halfHollow

unquoteDecl neitherOfNoᴸ = liftFun with-matches (quote neitherOfNo) neitherOfNoᴸ
unquoteDecl neitherOfHollowᴸ = liftFun with-matches (quote neitherOfHollow) neitherOfHollowᴸ
unquoteDecl neitherOfTwoᴸ = liftFun with-matches (quote neitherOfTwo) neitherOfTwoᴸ
unquoteDecl neitherOfFieldsᴸ = liftFun with-matches (quote neitherOfFields) neitherOfFieldsᴸ
unquoteDecl firstOfHollowᴸ = liftFun with-matches (quote firstOfHollow) firstOfHollowᴸ
unquoteDecl firstOfHalfᴸ = liftFun with-matches (quote firstOfHalf) firstOfHalfᴸ
unquoteDecl secondOfHalfᴸ = liftFun with-matches (quote secondOfHalf) secondOfHalfᴸ
unquoteDecl firstOfTwoᴸ = liftFun with-matches (quote firstOfTwo) firstOfTwoᴸ
unquoteDecl chooseOfTwoᴸ = liftFun with-matches (quote chooseOfTwo) chooseOfTwoᴸ
unquoteDecl chooseOfFieldsᴸ = liftFun with-matches (quote chooseOfFields) chooseOfFieldsᴸ
unquoteDecl swappedFieldsᴸ = liftFun with-matches (quote swappedFields) swappedFieldsᴸ
unquoteDecl twiceOfFieldsᴸ = liftFun with-matches (quote twiceOfFields) twiceOfFieldsᴸ
unquoteDecl twiceOfHalfᴸ = liftFun with-matches (quote twiceOfHalf) twiceOfHalfᴸ

-- Their translations. That the generated program is the one named is by `refl`.
f₀ p₀ : Supply
f₀ = left []
p₀ = left (left (right []))

OfCall : {τ : Ty} → Exp ∅ (nat ⊗ nat) → Exp (∅ ▸ nat ▸ nat) τ → (Supply → Lifted τ) → Set
OfCall e b f = Trᴾ (e of-pair b) (λ _ → f []) (below p₀) (below f₀)

neitherOfNoᵗ : OfCall noPairᴱ neitherᴮ neitherOfNoᴸ
neitherOfNoᵗ = at-call [] (neither-unfolds f₀) (noPairᵗ p₀) (neitherᵇ f₀)
neitherOfHollowᵗ : OfCall hollowᴱ neitherᴮ neitherOfHollowᴸ
neitherOfHollowᵗ = at-call [] (neither-unfolds f₀) (hollowᵗ p₀) (neitherᵇ f₀)
neitherOfTwoᵗ : OfCall twoPairsᴱ neitherᴮ neitherOfTwoᴸ
neitherOfTwoᵗ = at-call [] (neither-unfolds f₀) (twoPairsᵗ p₀) (neitherᵇ f₀)
neitherOfFieldsᵗ : OfCall twoFieldsᴱ neitherᴮ neitherOfFieldsᴸ
neitherOfFieldsᵗ = at-call [] (neither-unfolds f₀) (twoFieldsᵗ p₀) (neitherᵇ f₀)
firstOfHollowᵗ : OfCall hollowᴱ onlyFirstᴮ firstOfHollowᴸ
firstOfHollowᵗ = at-call [] (onlyFirst-unfolds f₀) (hollowᵗ p₀) (onlyFirstᵇ f₀)
firstOfHalfᵗ : OfCall halfHollowᴱ onlyFirstᴮ firstOfHalfᴸ
firstOfHalfᵗ = at-call [] (onlyFirst-unfolds f₀) (halfHollowᵗ p₀) (onlyFirstᵇ f₀)
secondOfHalfᵗ : OfCall halfHollowᴱ onlySecondᴮ secondOfHalfᴸ
secondOfHalfᵗ = at-call [] (onlySecond-unfolds f₀) (halfHollowᵗ p₀) (onlySecondᵇ f₀)
firstOfTwoᵗ : OfCall twoPairsᴱ onlyFirstᴮ firstOfTwoᴸ
firstOfTwoᵗ = at-call [] (onlyFirst-unfolds f₀) (twoPairsᵗ p₀) (onlyFirstᵇ f₀)
chooseOfTwoᵗ : OfCall twoPairsᴱ chooseᴮ chooseOfTwoᴸ
chooseOfTwoᵗ = at-call [] (choose-unfolds f₀) (twoPairsᵗ p₀) (chooseᵇ f₀)
chooseOfFieldsᵗ : OfCall twoFieldsᴱ chooseᴮ chooseOfFieldsᴸ
chooseOfFieldsᵗ = at-call [] (choose-unfolds f₀) (twoFieldsᵗ p₀) (chooseᵇ f₀)
swappedFieldsᵗ : OfCall twoFieldsᴱ swappedᴮ swappedFieldsᴸ
swappedFieldsᵗ = at-call [] (swapped-unfolds f₀) (twoFieldsᵗ p₀) (swappedᵇ f₀)
twiceOfFieldsᵗ : OfCall twoFieldsᴱ firstTwiceᴮ twiceOfFieldsᴸ
twiceOfFieldsᵗ = at-call [] (firstTwice-unfolds f₀) (twoFieldsᵗ p₀) (firstTwiceᵇ f₀)
twiceOfHalfᵗ : OfCall halfHollowᴱ firstTwiceᴮ twiceOfHalfᴸ
twiceOfHalfᵗ = at-call [] (firstTwice-unfolds f₀) (halfHollowᵗ p₀) (firstTwiceᵇ f₀)
