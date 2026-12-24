{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12F, part 4. What the rule gives. What it excludes is in CA12F.Faults. The expected answers were
-- worked out by hand; the source's order for `freshFour` and `nestedCoins` was read off its
-- output. Each list is compared with the source meaning and with the search of the
-- generated program.
module CA12F.Cases where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Examples hiding (one)
open import Meaning.Demand using (Ctx; ∅; Ty; nat; _⊗_; Exp; Args; here; there; call; Part)
open import Meaning.Answers using (results)
open import Meaning.Approximation using (Some)
open import Link.Statement using (AgreesFor)
open import Link.Read
open import Link.Translate using (below)
open import Link.Correct
open import Link.Places using (Curried; apply; Translates; TranslatesFor; var⁺)
open import CA12F.Spine
open import CA12F.Programs

------------------------------------------------------------------------
-- 1. Any function, any arguments, any caller. `Everywhere e f`: whatever the lifted
-- arguments `γ` are (failing, unfinished, sharing choices, decided or not), the ways of
-- demanding a part `p` of the result are the source derivations of `p`. The caller owes
-- the two premises of Link.Correct.

Everywhere : {Γ : Ctx} {τ : Ty} → Exp Γ τ → (Supply → Curried Γ (Lifted τ)) → Set
Everywhere {Γ} {τ} e f = (s : Supply) (δ : Decisions) (γ : Envᴸ Γ) → Clear (below s) δ → Foreign Γ (below s) γ
  → (p : Part τ) → Some τ p → Derivation δ (demand τ (apply Γ (f s) γ) p) tt ≅ Answer e δ γ p

everywhere : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} (f : Supply → Curried Γ (Lifted τ)) → Translates e f → Everywhere e f
everywhere f t s δ γ clear foreign p q = open-correct (t s) δ γ clear foreign p q

-- The same for a call, from the callee's translation and a spine alone, at any arity.
call-everywhere : {Γ Φ : Ctx} {τ : Ty} {c : Exp Φ τ} {as : Args Γ Φ} {gs : Envᴸ Γ → Envᴸ Φ} (f : Supply → Curried Φ (Lifted τ)) (s : Supply)
  → Translates c f → Spine Γ (right s) Φ as gs → (δ : Decisions) (γ : Envᴸ Γ) → Clear (below s) δ → Foreign Γ (below s) γ
  → (p : Part τ) → Some τ p → Derivation δ (demand τ (apply Φ (f (left s)) (gs γ)) p) tt ≅ Answer (call c as) δ γ p
call-everywhere f s t ts δ γ clear foreign p q = open-correct (call-of {f = f} s ts t) δ γ clear foreign p q

three-everywhere : Everywhere threeᴱ threeᴸ
three-everywhere = everywhere threeᴸ threeᵗ
four-everywhere : Everywhere fourᴱ fourᴸ
four-everywhere = everywhere fourᴸ fourᵗ
turned-everywhere : Everywhere turnedᴱ turnedᴸ
turned-everywhere = everywhere turnedᴸ turnedᵗ
nested-everywhere : Everywhere nestedᴱ nestedᴸ
nested-everywhere = everywhere nestedᴸ nestedᵗ

-- The rule without the macro. The first argument of `three` is the variable `b`, the
-- outermost but one of the caller's three.
turned-by-hand : TranslatesFor registered turned
turned-by-hand s = call-of s
  (ε⁺ ▹⁺ var⁺ (place 0 (right s)) (there here) ▹⁺ var⁺ (place 1 (right s)) here ▹⁺ var⁺ (place 2 (right s)) (there (there here)))
  threeᵗ

------------------------------------------------------------------------
-- 2. Answers. `Both e t vs`: the source and the search both have the list `vs`.

Both : Exp ∅ (nat ⊗ nat) → Pairᴸ → List (Nat × Nat) → List (Nat × Nat) → Set
Both e t source found = (results e ≡ source) × (search 9 [] (observePair t) ≡ outcome found exhausted)

three-values : Both valuesᴱ (valuesᴸ []) ((2 , 5) ∷ []) ((2 , 5) ∷ [])
three-values = refl , refl
-- The last argument fails, and nobody asks for it.
three-unused : Both unusedFailure₃ᴱ (unusedFailure₃ᴸ []) ((2 , 5) ∷ []) ((2 , 5) ∷ [])
three-unused = refl , refl
four-unused : Both unusedFailure₄ᴱ (unusedFailure₄ᴸ []) ((2 , 6) ∷ (4 , 6) ∷ []) ((2 , 6) ∷ (4 , 6) ∷ [])
four-unused = refl , refl

-- Different slots don't make effects independent. A variable in two slots is ONE choice,
-- and `coin` with `fresh coin` in the same two slots are two.
three-shared : Both sharedThreeᴱ (sharedThreeᴸ []) ((1 , 0) ∷ (2 , 3) ∷ []) ((1 , 0) ∷ (2 , 3) ∷ [])
three-shared = refl , refl
three-fresh : Both freshThreeᴱ (freshThreeᴸ []) ((1 , 0) ∷ (1 , 2) ∷ (2 , 1) ∷ (2 , 3) ∷ []) ((1 , 0) ∷ (1 , 2) ∷ (2 , 1) ∷ (2 , 3) ∷ [])
three-fresh = refl , refl

-- The same in four slots, where the callee makes a choice of its own. The two sides list
-- the answers in different orders. (4 , 3) comes from two different pairs of coins.
four-shared : Both sharedFourᴱ (sharedFourᴸ []) ((1 , 2) ∷ (4 , 2) ∷ (2 , 4) ∷ (4 , 4) ∷ []) ((1 , 2) ∷ (2 , 4) ∷ (4 , 2) ∷ (4 , 4) ∷ [])
four-shared = refl , refl
four-fresh : Both freshFourᴱ (freshFourᴸ [])
  ((1 , 2) ∷ (1 , 3) ∷ (4 , 2) ∷ (4 , 3) ∷ (2 , 3) ∷ (2 , 4) ∷ (4 , 3) ∷ (4 , 4) ∷ [])
  ((1 , 2) ∷ (1 , 3) ∷ (2 , 3) ∷ (2 , 4) ∷ (4 , 2) ∷ (4 , 3) ∷ (4 , 3) ∷ (4 , 4) ∷ [])
four-fresh = refl , refl
-- The coins in the second and the fourth slot. The second is read on one side only.
four-late : Both lateFourᴱ (lateFourᴸ [])
  ((2 , 3) ∷ (2 , 4) ∷ (0 , 3) ∷ (0 , 4) ∷ (1 , 3) ∷ (1 , 4) ∷ []) ((2 , 3) ∷ (2 , 4) ∷ (0 , 3) ∷ (0 , 4) ∷ (1 , 3) ∷ (1 , 4) ∷ [])
four-late = refl , refl
nested-coins : Both nestedCoinsᴱ (nestedCoinsᴸ [])
  ((1 , 3) ∷ (1 , 4) ∷ (0 , 3) ∷ (1 , 4) ∷ (2 , 4) ∷ (2 , 5) ∷ (1 , 4) ∷ (2 , 5) ∷ [])
  ((1 , 3) ∷ (1 , 4) ∷ (2 , 4) ∷ (2 , 5) ∷ (0 , 3) ∷ (1 , 4) ∷ (1 , 4) ∷ (2 , 5) ∷ [])
nested-coins = refl , refl

agree-three-shared : AgreesFor registered sharedThree
agree-three-shared = closed-correct sharedThreeᴸ (sharedThreeᵗ [])
agree-three-fresh : AgreesFor registered freshThree
agree-three-fresh = closed-correct freshThreeᴸ (freshThreeᵗ [])
agree-three-unused : AgreesFor registered unusedFailure₃
agree-three-unused = closed-correct unusedFailure₃ᴸ (unusedFailure₃ᵗ [])
agree-four-unused : AgreesFor registered unusedFailure₄
agree-four-unused = closed-correct unusedFailure₄ᴸ (unusedFailure₄ᵗ [])
agree-four-shared : AgreesFor registered sharedFour
agree-four-shared = closed-correct sharedFourᴸ (sharedFourᵗ [])
agree-four-fresh : AgreesFor registered freshFour
agree-four-fresh = closed-correct freshFourᴸ (freshFourᵗ [])
agree-four-late : AgreesFor registered lateFour
agree-four-late = closed-correct lateFourᴸ (lateFourᵗ [])
agree-nested : AgreesFor registered nestedCoins
agree-nested = closed-correct nestedCoinsᴸ (nestedCoinsᵗ [])
