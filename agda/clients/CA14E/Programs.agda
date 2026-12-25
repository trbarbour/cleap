{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14E, part 5. The guards and the programs. Everything lifted here is made by the
-- unchanged generator. A match isn't certified (test/refused/MatchOnPair.agda), so its
-- source side is a `Scoped` term, and the arms are those of CA14E.Expected.
module CA14E.Programs where

open import Kics.Base
open import Kics.Source
open import Kics.Lift using (Env; liftFun)
open import Kics.Runtime
open import Kics.Supplies using (sides; siblings)
open import Kics.Examples using (coin; coinᴸ; coinᴱ)
open import Kics.Types
open import Link.Certify hiding (empty)
open import Link.Translate
open import Link.Places
open import Link.Read using (Lifted; Envᴸ; valueᴸ)
open import Meaning.Demand hiding (Env)
open import Translated using (coinᵗ)
open import CA11H.Workload using (minus; minusᴸ; minusᴱ; lessᴱ; coin-links)
open import CA11H.Linked using (minusᵗ)
open import CA12G.Source
open import CA12G.Pair
open import CA14E.Scope
open import CA14E.Link
import CA14E.Expected as Hand

------------------------------------------------------------------------
-- 1. The guards

whenZero : Nat → Nat → Nat
whenZero zero    b = b
whenZero (suc _) b = failure

-- A pair that fails before its constructor, for the number `failure`.
cut-pair : Nat → Pair
cut-pair zero    = pair 0 0
cut-pair (suc n) = pair n n

unquoteDecl whenZeroᴸ whenZeroᴱ R-whenZero = certify coin-links (quote whenZero) whenZeroᴸ whenZeroᴱ R-whenZero
unquoteDecl cut-pairᴸ cut-pairᴱ R-cut-pair = certify R-whenZero (quote cut-pair) cut-pairᴸ cut-pairᴱ R-cut-pair

matched matchedSecond twiceFirst twiceBack second keep : Nat → Pair → Nat
matched       x (pair a b) = whenZero (minus x a) b
matchedSecond x (pair a b) = whenZero (minus x b) a
twiceFirst    x (pair a b) = whenZero (minus a a) x
twiceBack     x (pair a b) = whenZero (minus a a) a
second        x (pair a b) = b
keep          x (pair a b) = x

private
  base : Env
  base = envOf R-cut-pair

unquoteDecl matchedᴸ = liftFun base (quote matched) matchedᴸ
unquoteDecl matchedSecondᴸ = liftFun base (quote matchedSecond) matchedSecondᴸ
unquoteDecl twiceFirstᴸ = liftFun base (quote twiceFirst) twiceFirstᴸ
unquoteDecl twiceBackᴸ = liftFun base (quote twiceBack) twiceBackᴸ
unquoteDecl secondᴸ = liftFun base (quote second) secondᴸ
unquoteDecl keepᴸ = liftFun base (quote keep) keepᴸ

-- A second reading of the arms, which `certify` can do: the same right-hand sides with
-- the fields as arguments. The terms written by hand are those that it finds.
matched₃ matchedSecond₃ twiceFirst₃ twiceBack₃ second₃ keep₃ : Nat → Nat → Nat → Nat
matched₃       x a b = whenZero (minus x a) b
matchedSecond₃ x a b = whenZero (minus x b) a
twiceFirst₃    x a b = whenZero (minus a a) x
twiceBack₃     x a b = whenZero (minus a a) a
second₃        x a b = b
keep₃          x a b = x

matched₄ : Nat → Nat → Nat → Nat → Nat
matched₄ x d a b = whenZero (minus x a) b

unquoteDecl matched₃ᴸ matched₃ᴱ R₁ = certify R-cut-pair (quote matched₃) matched₃ᴸ matched₃ᴱ R₁
unquoteDecl matchedSecond₃ᴸ matchedSecond₃ᴱ R₂ = certify R₁ (quote matchedSecond₃) matchedSecond₃ᴸ matchedSecond₃ᴱ R₂
unquoteDecl twiceFirst₃ᴸ twiceFirst₃ᴱ R₃ = certify R₂ (quote twiceFirst₃) twiceFirst₃ᴸ twiceFirst₃ᴱ R₃
unquoteDecl twiceBack₃ᴸ twiceBack₃ᴱ R₇ = certify R₃ (quote twiceBack₃) twiceBack₃ᴸ twiceBack₃ᴱ R₇
unquoteDecl second₃ᴸ second₃ᴱ R₄ = certify R₇ (quote second₃) second₃ᴸ second₃ᴱ R₄
unquoteDecl keep₃ᴸ keep₃ᴱ R₅ = certify R₄ (quote keep₃) keep₃ᴸ keep₃ᴱ R₅
unquoteDecl matched₄ᴸ matched₄ᴱ R₆ = certify R₅ (quote matched₄) matched₄ᴸ matched₄ᴱ R₆

by-hand : (lessᴱ ≡ Hand.less) × (minusᴱ ≡ Hand.minus) × (whenZeroᴱ ≡ Hand.whenZero)
        × (matched₃ᴱ ≡ Hand.matched) × (matchedSecond₃ᴱ ≡ Hand.matchedSecond) × (twiceFirst₃ᴱ ≡ Hand.twiceFirst)
        × (twiceBack₃ᴱ ≡ Hand.twiceBack) × (second₃ᴱ ≡ Hand.second) × (keep₃ᴱ ≡ Hand.keep) × (matched₄ᴱ ≡ Hand.matched-beneath-two)
by-hand = refl , refl , refl , refl , refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. A guard with its arm, for any scope. `x`, `a` and `b` are the places of the three
-- variables, so the same guard can stand beneath any number of binders.

record Guard (G : Supply → Natᴸ → Pairᴸ → Natᴸ) : Set where
  field
    armᴱ : {Γ : Ctx} → Var Γ nat → Var Γ nat → Var Γ nat → Exp Γ nat
    armᴸ : Supply → Natᴸ → Natᴸ → Natᴸ → Natᴸ
    on-pair   : (s : Supply) (x a b : Natᴸ) → G s x (pairᴸ a b) ≡ armᴸ s x a b
    on-choice : (s : Supply) (x : Natᴸ) (i : ID) (l r : Pairᴸ) → G s x (choiceᴾ i l r) ≡ choiceᴺ i (G s x l) (G s x r)
    on-fail   : (s : Supply) (x : Natᴸ) → G s x failᴾ ≡ failᴺ
    armᵗ : {Γ : Ctx} (s : Supply) (x a b : Var Γ nat) → Tr Γ nat (armᴱ x a b) (λ γ → armᴸ s (valueᴸ x γ) (valueᴸ a γ) (valueᴸ b γ)) (below s)
open Guard public

whenZeroᵗ : TranslatesFor R-whenZero whenZero
whenZeroᵗ s = rec⁺ s (λ { s n (_ , p) → whenZeroᴸ s n p }) (there here) (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → var⁺ s here) (λ s → failᵗ λ _ → refl) (λ s i ()) (λ s i _ ())

-- whenZero (minus x y) z, for three variables.
testᴱ : {Γ : Ctx} → Var Γ nat → Var Γ nat → Var Γ nat → Exp Γ nat
testᴱ x y z = call whenZeroᴱ (ε ▹ call minusᴱ (ε ▹ var x ▹ var y) ▹ var z)

testᴸ : Supply → Natᴸ → Natᴸ → Natᴸ → Natᴸ
testᴸ s x y z = whenZeroᴸ (left s) (minusᴸ (left (left (right s))) x y) z

testᵗ : {Γ : Ctx} (s : Supply) (x y z : Var Γ nat) → Tr Γ nat (testᴱ x y z) (λ γ → testᴸ s (valueᴸ x γ) (valueᴸ y γ) (valueᴸ z γ)) (below s)
testᵗ s x y z = call⁺ s (two-args⁺ (right s) (call⁺ _ (two-args⁺ _ (var⁺ _ x) (var⁺ _ y)) (minusᵗ _)) (var⁺ _ z)) (whenZeroᵗ (left s))

matchedᵍ : Guard matchedᴸ
matchedᵍ = record { armᴱ = λ x a b → testᴱ x a b ; armᴸ = λ s x a b → testᴸ s x a b ; armᵗ = λ s x a b → testᵗ s x a b
  ; on-pair = λ _ _ _ _ → refl ; on-choice = λ _ _ _ _ _ → refl ; on-fail = λ _ _ → refl }
matchedSecondᵍ : Guard matchedSecondᴸ
matchedSecondᵍ = record { armᴱ = λ x a b → testᴱ x b a ; armᴸ = λ s x a b → testᴸ s x b a ; armᵗ = λ s x a b → testᵗ s x b a
  ; on-pair = λ _ _ _ _ → refl ; on-choice = λ _ _ _ _ _ → refl ; on-fail = λ _ _ → refl }
twiceFirstᵍ : Guard twiceFirstᴸ
twiceFirstᵍ = record { armᴱ = λ x a b → testᴱ a a x ; armᴸ = λ s x a b → testᴸ s a a x ; armᵗ = λ s x a b → testᵗ s a a x
  ; on-pair = λ _ _ _ _ → refl ; on-choice = λ _ _ _ _ _ → refl ; on-fail = λ _ _ → refl }
twiceBackᵍ : Guard twiceBackᴸ
twiceBackᵍ = record { armᴱ = λ x a b → testᴱ a a a ; armᴸ = λ s x a b → testᴸ s a a a ; armᵗ = λ s x a b → testᵗ s a a a
  ; on-pair = λ _ _ _ _ → refl ; on-choice = λ _ _ _ _ _ → refl ; on-fail = λ _ _ → refl }
secondᵍ : Guard secondᴸ
secondᵍ = record { armᴱ = λ x a b → var b ; armᴸ = λ s x a b → b ; armᵗ = λ s x a b → var⁺ s b
  ; on-pair = λ _ _ _ _ → refl ; on-choice = λ _ _ _ _ _ → refl ; on-fail = λ _ _ → refl }
keepᵍ : Guard keepᴸ
keepᵍ = record { armᴱ = λ x a b → var x ; armᴸ = λ s x a b → x ; armᵗ = λ s x a b → var⁺ s x
  ; on-pair = λ _ _ _ _ → refl ; on-choice = λ _ _ _ _ _ → refl ; on-fail = λ _ _ → refl }

-- The arm beneath one binder is the term written by hand, and so it is beneath two.
Beneath-one : {G : Supply → Natᴸ → Pairᴸ → Natᴸ} → Guard G → Hand.Arm → Set
Beneath-one g e = armᴱ g (there (there here)) (there here) here ≡ e

arms : Beneath-one matchedᵍ Hand.matched × Beneath-one matchedSecondᵍ Hand.matchedSecond × Beneath-one twiceFirstᵍ Hand.twiceFirst
     × Beneath-one twiceBackᵍ Hand.twiceBack × Beneath-one secondᵍ Hand.second × Beneath-one keepᵍ Hand.keep
     × (armᴱ matchedᵍ (there (there (there here))) (there here) here ≡ Hand.matched-beneath-two)
arms = refl , refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. A guard applied to a variable of the scope and a pair, at the place `s`: the guard
-- at the left, and the pair the second argument at the right.

pair-place : Supply → Supply
pair-place s = left (right (right s))

guard-match : {Γ : Ctx} {G : Supply → Natᴸ → Pairᴸ → Natᴸ} → Guard G → Var Γ nat → Exp Γ (nat ⊗ nat) → Matchᴾ Γ nat
guard-match g x e = e of-pair armᴱ g (there (there x)) (there here) here

guardᵗ : {Γ : Ctx} {G : Supply → Natᴸ → Pairᴸ → Natᴸ} (g : Guard G) (s : Supply) (x : Var Γ nat) {e : Exp Γ (nat ⊗ nat)} {p : Envᴸ Γ → Pairᴸ}
       → Tr Γ (nat ⊗ nat) e p (below (pair-place s))
       → Trᴾ (guard-match g x e) (λ γ → G (left s) (valueᴸ x γ) (p γ)) (below (pair-place s)) (below (left s))
guardᵗ {G = G} g s x t = record { G = λ q γ → G (left s) (valueᴸ x γ) q ; calls = λ _ → refl
  ; unfolds = record { at-pair = λ a b γ → on-pair g (left s) (valueᴸ x γ) a b ; at-choice = λ i l r γ → on-choice g (left s) (valueᴸ x γ) i l r
                     ; at-fail = λ γ → on-fail g (left s) (valueᴸ x γ) }
  ; scrutineeᵗ = t ; bodyᵗ = armᵗ g (left s) (there (there x)) (there here) here ; apart = λ i a b → sides [] (false ∷ true ∷ []) s i b a }

------------------------------------------------------------------------
-- 4. What is bound and what is paired, at their places

module _ {Γ : Ctx} (s : Supply) where
  a-coin : Tr Γ nat (call coinᴱ ε) (λ _ → coinᴸ (left s)) (below s)
  a-coin = call⁺ s (no-args⁺ _) (coinᵗ (left s))

numeral : {Γ : Ctx} → Nat → Exp Γ nat
numeral zero    = zeroᵉ
numeral (suc n) = sucᵉ (numeral n)
numeralᴸ : Nat → Natᴸ
numeralᴸ zero    = zeroᴸ
numeralᴸ (suc n) = sucᴸ (numeralᴸ n)
numeralᵗ : {Γ : Ctx} (n : Nat) (s : Supply) → Tr Γ nat (numeral n) (λ _ → numeralᴸ n) (below s)
numeralᵗ zero    s = zero⁺ s
numeralᵗ (suc n) s = suc⁺ s (numeralᵗ n (left s))

cut-pairᵗ : TranslatesFor R-cut-pair cut-pair
cut-pairᵗ s = rec⁺ s (λ s n _ → cut-pairᴸ s n) here (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → pair⁺ s (zero⁺ _) (zero⁺ _))
  (λ s → inᵗ (λ { i (inl ()) ; i (inr ()) }) (pairᵗ (λ _ → refl) (varᵗ (there here) λ _ → refl) (varᵗ (there here) λ _ → refl) λ i ()))
  (λ s i ()) (λ s i _ ())

One Two : Ctx
One = ∅ ▸ nat
Two = ∅ ▸ nat ▸ nat

apartᴱ with-xᴱ hollowᴱ no-pairᴱ : Exp One (nat ⊗ nat)
apartᴱ   = pairᵉ (call coinᴱ ε) (call coinᴱ ε)
with-xᴱ  = pairᵉ (var here) (call coinᴱ ε)
hollowᴱ  = pairᵉ failᵉ failᵉ
no-pairᴱ = call cut-pairᴱ (ε ▹ failᵉ)
doubledᴱ : Exp Two (nat ⊗ nat)
doubledᴱ = pairᵉ (var here) (var here)

-- `beneath-one s o p g` : bind x ⇐ o inn g x p
beneath-one : {G : Supply → Natᴸ → Pairᴸ → Natᴸ} → Exp ∅ nat → Exp One (nat ⊗ nat) → Guard G → Scoped ∅ nat
beneath-one o p g = binding o (matching (guard-match g here p))
-- bind x ⇐ coin inn (bind d ⇐ fresh coin inn g x (pair d d))
beneath-two : {G : Supply → Natᴸ → Pairᴸ → Natᴸ} → Guard G → Scoped ∅ nat
beneath-two g = binding (call coinᴱ ε) (binding (call coinᴱ ε) (matching (guard-match g (there here) doubledᴱ)))

-- The region in which such a program chooses, the outer value first.
Regions : Supply → Region
Regions s = below (left s) ∪ (below (pair-place (right s)) ∪ below (left (right s)))

private
  outer-apart : (s : Supply) → Apart (below (left s)) (below (pair-place (right s)) ∪ below (left (right s)))
  outer-apart s i a (inl b) = sides [] (false ∷ true ∷ true ∷ []) s i a b
  outer-apart s i a (inr b) = sides [] (false ∷ []) s i a b

module _ {G : Supply → Natᴸ → Pairᴸ → Natᴸ} (g : Guard G) {o : Exp ∅ nat} {oᴸ : Natᴸ} {p : Exp One (nat ⊗ nat)} {pᴸ : Envᴸ One → Pairᴸ}
  (f : Supply → Natᴸ) (is : f [] ≡ G (left (right [])) oᴸ (pᴸ (tt , oᴸ))) where

  beneath-oneᵗ : Tr ∅ nat o (λ _ → oᴸ) (below (left [])) → Tr One (nat ⊗ nat) p pᴸ (below (pair-place (right [])))
               → Trˢ (beneath-one o p g) (λ _ → f []) (Regions [])
  beneath-oneᵗ t u = bindingᵗ (λ _ → is) t (matchingᵗ (guardᵗ g (right []) here u)) (outer-apart [])

-- Beneath a second binder, whose value is in both fields.
module _ {G : Supply → Natᴸ → Pairᴸ → Natᴸ} (g : Guard G) (f : Supply → Natᴸ)
  (is : f [] ≡ G (left (right (right []))) (coinᴸ (left (left []))) (pairᴸ (coinᴸ (left (left (right [])))) (coinᴸ (left (left (right [])))))) where

  beneath-twoᵗ : Trˢ (beneath-two g) (λ _ → f []) (below (left []) ∪ Regions (right []))
  beneath-twoᵗ = bindingᵗ (λ _ → is) (a-coin (left []))
    (bindingᵗ {f = λ { (_ , x) → G (left (right (right []))) x (pairᴸ (coinᴸ (left (left (right [])))) (coinᴸ (left (left (right []))))) }}
      (λ _ → refl) (a-coin (left (right []))) (matchingᵗ (guardᵗ g (right (right [])) (there here) (pair⁺ _ (var⁺ _ here) (var⁺ _ here)))) (outer-apart (right [])))
    λ { i a (inl b) → sides [] (false ∷ []) [] i a b
      ; i a (inr (inl b)) → sides [] (false ∷ true ∷ true ∷ true ∷ []) [] i a b
      ; i a (inr (inr b)) → sides [] (false ∷ true ∷ []) [] i a b }

------------------------------------------------------------------------
-- 5. The programs. First each guard with each of three pairs: two fresh draws, the
-- outer value beside a fresh draw, and one more draw in both fields.

matchedApart matchedSecondApart twiceFirstApart twiceBackApart secondApart keepApart : Nat
matchedApart = bind x ⇐ coin inn matched x (pair (fresh coin) (fresh coin))
matchedSecondApart = bind x ⇐ coin inn matchedSecond x (pair (fresh coin) (fresh coin))
twiceFirstApart = bind x ⇐ coin inn twiceFirst x (pair (fresh coin) (fresh coin))
twiceBackApart = bind x ⇐ coin inn twiceBack x (pair (fresh coin) (fresh coin))
secondApart = bind x ⇐ coin inn second x (pair (fresh coin) (fresh coin))
keepApart = bind x ⇐ coin inn keep x (pair (fresh coin) (fresh coin))

matchedWithX matchedSecondWithX twiceFirstWithX twiceBackWithX secondWithX keepWithX : Nat
matchedWithX = bind x ⇐ coin inn matched x (pair x (fresh coin))
matchedSecondWithX = bind x ⇐ coin inn matchedSecond x (pair x (fresh coin))
twiceFirstWithX = bind x ⇐ coin inn twiceFirst x (pair x (fresh coin))
twiceBackWithX = bind x ⇐ coin inn twiceBack x (pair x (fresh coin))
secondWithX = bind x ⇐ coin inn second x (pair x (fresh coin))
keepWithX = bind x ⇐ coin inn keep x (pair x (fresh coin))

matchedDoubled matchedSecondDoubled twiceFirstDoubled twiceBackDoubled secondDoubled keepDoubled : Nat
matchedDoubled = bind x ⇐ coin inn (bind d ⇐ fresh coin inn matched x (pair d d))
matchedSecondDoubled = bind x ⇐ coin inn (bind d ⇐ fresh coin inn matchedSecond x (pair d d))
twiceFirstDoubled = bind x ⇐ coin inn (bind d ⇐ fresh coin inn twiceFirst x (pair d d))
twiceBackDoubled = bind x ⇐ coin inn (bind d ⇐ fresh coin inn twiceBack x (pair d d))
secondDoubled = bind x ⇐ coin inn (bind d ⇐ fresh coin inn second x (pair d d))
keepDoubled = bind x ⇐ coin inn (bind d ⇐ fresh coin inn keep x (pair d d))

-- Then failures, and three numbers of which two are equal.
matchedHollow keepHollow matchedNoPair keepNoPair keepNoOuter secondNoOuter matchedFirst matchedSecondOnly matchedNone swappedFirst swappedSecondOnly : Nat
matchedHollow = bind x ⇐ coin inn matched x (pair failure failure)
keepHollow = bind x ⇐ coin inn keep x (pair failure failure)
matchedNoPair = bind x ⇐ coin inn matched x (cut-pair failure)
keepNoPair = bind x ⇐ coin inn keep x (cut-pair failure)
keepNoOuter = bind x ⇐ failure inn keep x (pair 0 1)
secondNoOuter = bind x ⇐ failure inn second x (pair 0 1)
matchedFirst = bind x ⇐ 2 inn matched x (pair 2 5)
matchedSecondOnly = bind x ⇐ 5 inn matched x (pair 2 5)
matchedNone = bind x ⇐ 2 inn matched x (pair 5 5)
swappedFirst = bind x ⇐ 2 inn matchedSecond x (pair 2 5)
swappedSecondOnly = bind x ⇐ 5 inn matchedSecond x (pair 2 5)

private
  with-guards : Env
  with-guards = record base { functions =
      (quote matched , quote matchedᴸ) ∷ (quote matchedSecond , quote matchedSecondᴸ) ∷ (quote twiceFirst , quote twiceFirstᴸ)
    ∷ (quote twiceBack , quote twiceBackᴸ) ∷ (quote second , quote secondᴸ) ∷ (quote keep , quote keepᴸ) ∷ Env.functions base }

unquoteDecl matchedApartᴸ = liftFun with-guards (quote matchedApart) matchedApartᴸ
unquoteDecl matchedSecondApartᴸ = liftFun with-guards (quote matchedSecondApart) matchedSecondApartᴸ
unquoteDecl twiceFirstApartᴸ = liftFun with-guards (quote twiceFirstApart) twiceFirstApartᴸ
unquoteDecl twiceBackApartᴸ = liftFun with-guards (quote twiceBackApart) twiceBackApartᴸ
unquoteDecl secondApartᴸ = liftFun with-guards (quote secondApart) secondApartᴸ
unquoteDecl keepApartᴸ = liftFun with-guards (quote keepApart) keepApartᴸ
unquoteDecl matchedWithXᴸ = liftFun with-guards (quote matchedWithX) matchedWithXᴸ
unquoteDecl matchedSecondWithXᴸ = liftFun with-guards (quote matchedSecondWithX) matchedSecondWithXᴸ
unquoteDecl twiceFirstWithXᴸ = liftFun with-guards (quote twiceFirstWithX) twiceFirstWithXᴸ
unquoteDecl twiceBackWithXᴸ = liftFun with-guards (quote twiceBackWithX) twiceBackWithXᴸ
unquoteDecl secondWithXᴸ = liftFun with-guards (quote secondWithX) secondWithXᴸ
unquoteDecl keepWithXᴸ = liftFun with-guards (quote keepWithX) keepWithXᴸ
unquoteDecl matchedDoubledᴸ = liftFun with-guards (quote matchedDoubled) matchedDoubledᴸ
unquoteDecl matchedSecondDoubledᴸ = liftFun with-guards (quote matchedSecondDoubled) matchedSecondDoubledᴸ
unquoteDecl twiceFirstDoubledᴸ = liftFun with-guards (quote twiceFirstDoubled) twiceFirstDoubledᴸ
unquoteDecl twiceBackDoubledᴸ = liftFun with-guards (quote twiceBackDoubled) twiceBackDoubledᴸ
unquoteDecl secondDoubledᴸ = liftFun with-guards (quote secondDoubled) secondDoubledᴸ
unquoteDecl keepDoubledᴸ = liftFun with-guards (quote keepDoubled) keepDoubledᴸ
unquoteDecl matchedHollowᴸ = liftFun with-guards (quote matchedHollow) matchedHollowᴸ
unquoteDecl keepHollowᴸ = liftFun with-guards (quote keepHollow) keepHollowᴸ
unquoteDecl matchedNoPairᴸ = liftFun with-guards (quote matchedNoPair) matchedNoPairᴸ
unquoteDecl keepNoPairᴸ = liftFun with-guards (quote keepNoPair) keepNoPairᴸ
unquoteDecl keepNoOuterᴸ = liftFun with-guards (quote keepNoOuter) keepNoOuterᴸ
unquoteDecl secondNoOuterᴸ = liftFun with-guards (quote secondNoOuter) secondNoOuterᴸ
unquoteDecl matchedFirstᴸ = liftFun with-guards (quote matchedFirst) matchedFirstᴸ
unquoteDecl matchedSecondOnlyᴸ = liftFun with-guards (quote matchedSecondOnly) matchedSecondOnlyᴸ
unquoteDecl matchedNoneᴸ = liftFun with-guards (quote matchedNone) matchedNoneᴸ
unquoteDecl swappedFirstᴸ = liftFun with-guards (quote swappedFirst) swappedFirstᴸ
unquoteDecl swappedSecondOnlyᴸ = liftFun with-guards (quote swappedSecondOnly) swappedSecondOnlyᴸ

-- Their translations. That the generated program is the one named is by `refl`.
private
  o₀ p₀ : Supply
  o₀ = left []
  p₀ = pair-place (right [])

apartᵗ : Tr One (nat ⊗ nat) apartᴱ (λ _ → pairᴸ (coinᴸ (left (left p₀))) (coinᴸ (left (left (right p₀))))) (below p₀)
apartᵗ = pair⁺ p₀ (a-coin _) (a-coin _)
with-xᵗ : Tr One (nat ⊗ nat) with-xᴱ (λ γ → pairᴸ (snd γ) (coinᴸ (left (left (right p₀))))) (below p₀)
with-xᵗ = pair⁺ p₀ (var⁺ _ here) (a-coin _)
hollowᵗ : Tr One (nat ⊗ nat) hollowᴱ (λ _ → pairᴸ failᴺ failᴺ) (below p₀)
hollowᵗ = pair⁺ p₀ (fail⁺ _ λ _ → refl) (fail⁺ _ λ _ → refl)
no-pairᵗ : Tr One (nat ⊗ nat) no-pairᴱ (λ _ → cut-pairᴸ (left p₀) failᴺ) (below p₀)
no-pairᵗ = call⁺ p₀ (one-arg⁺ _ (fail⁺ _ λ _ → refl)) (cut-pairᵗ (left p₀))
numbersᵗ : (m n : Nat) → Tr One (nat ⊗ nat) (pairᵉ (numeral m) (numeral n)) (λ _ → pairᴸ (numeralᴸ m) (numeralᴸ n)) (below p₀)
numbersᵗ m n = pair⁺ p₀ (numeralᵗ m _) (numeralᵗ n _)

Apartˢ WithXˢ Doubledˢ : {G : Supply → Natᴸ → Pairᴸ → Natᴸ} → Guard G → Scoped ∅ nat
Apartˢ g = beneath-one (call coinᴱ ε) apartᴱ g
WithXˢ g = beneath-one (call coinᴱ ε) with-xᴱ g
Doubledˢ g = beneath-two g

Program : Scoped ∅ nat → (Supply → Natᴸ) → Set
Program s f = Trˢ s (λ _ → f []) (Regions [])

matchedApartᵗ : Program (Apartˢ matchedᵍ) matchedApartᴸ
matchedApartᵗ = beneath-oneᵗ matchedᵍ matchedApartᴸ refl (a-coin o₀) apartᵗ
matchedSecondApartᵗ : Program (Apartˢ matchedSecondᵍ) matchedSecondApartᴸ
matchedSecondApartᵗ = beneath-oneᵗ matchedSecondᵍ matchedSecondApartᴸ refl (a-coin o₀) apartᵗ
twiceFirstApartᵗ : Program (Apartˢ twiceFirstᵍ) twiceFirstApartᴸ
twiceFirstApartᵗ = beneath-oneᵗ twiceFirstᵍ twiceFirstApartᴸ refl (a-coin o₀) apartᵗ
twiceBackApartᵗ : Program (Apartˢ twiceBackᵍ) twiceBackApartᴸ
twiceBackApartᵗ = beneath-oneᵗ twiceBackᵍ twiceBackApartᴸ refl (a-coin o₀) apartᵗ
secondApartᵗ : Program (Apartˢ secondᵍ) secondApartᴸ
secondApartᵗ = beneath-oneᵗ secondᵍ secondApartᴸ refl (a-coin o₀) apartᵗ
keepApartᵗ : Program (Apartˢ keepᵍ) keepApartᴸ
keepApartᵗ = beneath-oneᵗ keepᵍ keepApartᴸ refl (a-coin o₀) apartᵗ
matchedWithXᵗ : Program (WithXˢ matchedᵍ) matchedWithXᴸ
matchedWithXᵗ = beneath-oneᵗ matchedᵍ matchedWithXᴸ refl (a-coin o₀) with-xᵗ
matchedSecondWithXᵗ : Program (WithXˢ matchedSecondᵍ) matchedSecondWithXᴸ
matchedSecondWithXᵗ = beneath-oneᵗ matchedSecondᵍ matchedSecondWithXᴸ refl (a-coin o₀) with-xᵗ
twiceFirstWithXᵗ : Program (WithXˢ twiceFirstᵍ) twiceFirstWithXᴸ
twiceFirstWithXᵗ = beneath-oneᵗ twiceFirstᵍ twiceFirstWithXᴸ refl (a-coin o₀) with-xᵗ
twiceBackWithXᵗ : Program (WithXˢ twiceBackᵍ) twiceBackWithXᴸ
twiceBackWithXᵗ = beneath-oneᵗ twiceBackᵍ twiceBackWithXᴸ refl (a-coin o₀) with-xᵗ
secondWithXᵗ : Program (WithXˢ secondᵍ) secondWithXᴸ
secondWithXᵗ = beneath-oneᵗ secondᵍ secondWithXᴸ refl (a-coin o₀) with-xᵗ
keepWithXᵗ : Program (WithXˢ keepᵍ) keepWithXᴸ
keepWithXᵗ = beneath-oneᵗ keepᵍ keepWithXᴸ refl (a-coin o₀) with-xᵗ
matchedDoubledᵗ : Trˢ (Doubledˢ matchedᵍ) (λ _ → matchedDoubledᴸ []) (below (left []) ∪ Regions (right []))
matchedDoubledᵗ = beneath-twoᵗ matchedᵍ matchedDoubledᴸ refl
matchedSecondDoubledᵗ : Trˢ (Doubledˢ matchedSecondᵍ) (λ _ → matchedSecondDoubledᴸ []) (below (left []) ∪ Regions (right []))
matchedSecondDoubledᵗ = beneath-twoᵗ matchedSecondᵍ matchedSecondDoubledᴸ refl
twiceFirstDoubledᵗ : Trˢ (Doubledˢ twiceFirstᵍ) (λ _ → twiceFirstDoubledᴸ []) (below (left []) ∪ Regions (right []))
twiceFirstDoubledᵗ = beneath-twoᵗ twiceFirstᵍ twiceFirstDoubledᴸ refl
twiceBackDoubledᵗ : Trˢ (Doubledˢ twiceBackᵍ) (λ _ → twiceBackDoubledᴸ []) (below (left []) ∪ Regions (right []))
twiceBackDoubledᵗ = beneath-twoᵗ twiceBackᵍ twiceBackDoubledᴸ refl
secondDoubledᵗ : Trˢ (Doubledˢ secondᵍ) (λ _ → secondDoubledᴸ []) (below (left []) ∪ Regions (right []))
secondDoubledᵗ = beneath-twoᵗ secondᵍ secondDoubledᴸ refl
keepDoubledᵗ : Trˢ (Doubledˢ keepᵍ) (λ _ → keepDoubledᴸ []) (below (left []) ∪ Regions (right []))
keepDoubledᵗ = beneath-twoᵗ keepᵍ keepDoubledᴸ refl
matchedHollowᵗ : Program (beneath-one (call coinᴱ ε) hollowᴱ matchedᵍ) matchedHollowᴸ
matchedHollowᵗ = beneath-oneᵗ matchedᵍ matchedHollowᴸ refl (a-coin o₀) hollowᵗ
keepHollowᵗ : Program (beneath-one (call coinᴱ ε) hollowᴱ keepᵍ) keepHollowᴸ
keepHollowᵗ = beneath-oneᵗ keepᵍ keepHollowᴸ refl (a-coin o₀) hollowᵗ
matchedNoPairᵗ : Program (beneath-one (call coinᴱ ε) no-pairᴱ matchedᵍ) matchedNoPairᴸ
matchedNoPairᵗ = beneath-oneᵗ matchedᵍ matchedNoPairᴸ refl (a-coin o₀) no-pairᵗ
keepNoPairᵗ : Program (beneath-one (call coinᴱ ε) no-pairᴱ keepᵍ) keepNoPairᴸ
keepNoPairᵗ = beneath-oneᵗ keepᵍ keepNoPairᴸ refl (a-coin o₀) no-pairᵗ
keepNoOuterᵗ : Program (beneath-one failᵉ (pairᵉ (numeral 0) (numeral 1)) keepᵍ) keepNoOuterᴸ
keepNoOuterᵗ = beneath-oneᵗ keepᵍ keepNoOuterᴸ refl (fail⁺ o₀ λ _ → refl) (numbersᵗ 0 1)
secondNoOuterᵗ : Program (beneath-one failᵉ (pairᵉ (numeral 0) (numeral 1)) secondᵍ) secondNoOuterᴸ
secondNoOuterᵗ = beneath-oneᵗ secondᵍ secondNoOuterᴸ refl (fail⁺ o₀ λ _ → refl) (numbersᵗ 0 1)
matchedFirstᵗ : Program (beneath-one (numeral 2) (pairᵉ (numeral 2) (numeral 5)) matchedᵍ) matchedFirstᴸ
matchedFirstᵗ = beneath-oneᵗ matchedᵍ matchedFirstᴸ refl (numeralᵗ 2 o₀) (numbersᵗ 2 5)
matchedSecondOnlyᵗ : Program (beneath-one (numeral 5) (pairᵉ (numeral 2) (numeral 5)) matchedᵍ) matchedSecondOnlyᴸ
matchedSecondOnlyᵗ = beneath-oneᵗ matchedᵍ matchedSecondOnlyᴸ refl (numeralᵗ 5 o₀) (numbersᵗ 2 5)
matchedNoneᵗ : Program (beneath-one (numeral 2) (pairᵉ (numeral 5) (numeral 5)) matchedᵍ) matchedNoneᴸ
matchedNoneᵗ = beneath-oneᵗ matchedᵍ matchedNoneᴸ refl (numeralᵗ 2 o₀) (numbersᵗ 5 5)
swappedFirstᵗ : Program (beneath-one (numeral 2) (pairᵉ (numeral 2) (numeral 5)) matchedSecondᵍ) swappedFirstᴸ
swappedFirstᵗ = beneath-oneᵗ matchedSecondᵍ swappedFirstᴸ refl (numeralᵗ 2 o₀) (numbersᵗ 2 5)
swappedSecondOnlyᵗ : Program (beneath-one (numeral 5) (pairᵉ (numeral 2) (numeral 5)) matchedSecondᵍ) swappedSecondOnlyᴸ
swappedSecondOnlyᵗ = beneath-oneᵗ matchedSecondᵍ swappedSecondOnlyᴸ refl (numeralᵗ 5 o₀) (numbersᵗ 2 5)

------------------------------------------------------------------------
-- 6. The arms of `twiceFirst` and `twiceBack` as they would be if each use of the first
-- field were a draw of its own. These have no match, so `certify` takes them.

redrawnFirst redrawnBack : Nat
redrawnFirst = bind x ⇐ coin inn whenZero (minus (fresh coin) (fresh coin)) x
redrawnBack  = whenZero (minus coin (fresh coin)) (fresh coin)

unquoteDecl redrawnFirstᴸ redrawnFirstᴱ R₈ = certify R₆ (quote redrawnFirst) redrawnFirstᴸ redrawnFirstᴱ R₈
unquoteDecl redrawnBackᴸ redrawnBackᴱ R₉ = certify R₈ (quote redrawnBack) redrawnBackᴸ redrawnBackᴱ R₉

------------------------------------------------------------------------
-- 7. An open program. The caller's value `c` is bound again as `x`, and it is also the
-- first field.

called : Nat → Nat
called c = bind x ⇐ c inn matched x (pair c (fresh coin))

unquoteDecl calledᴸ = liftFun with-guards (quote called) calledᴸ

calledˢ : Scoped One nat
calledˢ = binding (var here) (matching (guard-match matchedᵍ here (pairᵉ (var (there here)) (call coinᴱ ε))))

calledᵗ : (s : Supply) → Trˢ calledˢ (λ γ → calledᴸ s (snd γ)) (Regions s)
calledᵗ s = bindingᵗ (λ _ → refl) (var⁺ (left s) here) (matchingᵗ (guardᵗ matchedᵍ (right s) here (pair⁺ _ (var⁺ _ (there here)) (a-coin _)))) (outer-apart s)
