{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35P, the theorems. A numeral has no keys (1). So the list that leaves the amount out is the installed
-- client's list, key for key in the same order (2). With it everything that the client says is the same: the answers,
-- what is told of the status at once, and the settled outcome, for every offer, supply, environment, budget and fuel (3).
module CA35P.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Natᴸ ; Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ ; valueᴸ)
open import Meaning.Demand using (Ctx ; Var ; here ; there ; _▸_ ; nat ; _⊗_ ; Exp)
open import Search.Programs using (numᴸ)
import CA19F.Client as Installed
import CA19F.ClientRight as Landed
open import CA19F.Package using (Offer ; checked ; ordinary ; Package ; tree ; hints-for)
open import CA19F.Program using (Program ; draw ; test ; Point ; at-test ; keysᴱ ; keys-of)
open import CA19F.Right using (Right)
open import CA18B.Hints using (keysᴺ)
open import CA21L.Distinct using (distinct-indexed ; keys-indexed ; same-keys)
import CA24P.Package as Copy
open import CA34P.Right using (same-route)
open import CA34P.Target using (Target)
open import CA35P.Skip

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. A NUMERAL HAS NO KEYS

numeral-has-none : (n : Nat) → keysᴺ (numᴸ n) ≡ []
numeral-has-none zero    = refl
numeral-has-none (suc n) = numeral-has-none n

------------------------------------------------------------------------
-- 2. THE SAME LIST

-- Any argument without keys can be left out, wherever it stands.
nothing-lost : (x : Var Γ nat) (γ : Envᴸ Γ) → keysᴺ (valueᴸ x γ) ≡ [] → keys-but x γ ≡ keysᴱ Γ γ
nothing-lost (here {Γ})            (γ , a) h = sym (trans (cong (keysᴱ Γ γ ++_) h) (end (keysᴱ Γ γ)))
  where
  end : (is : List ID) → is ++ [] ≡ is
  end []       = refl
  end (i ∷ is) = cong (i ∷_) (end is)
nothing-lost (there {σ = nat} x)   (γ , a) h = cong (_++ keysᴺ a) (nothing-lost x γ h)
nothing-lost (there {σ = _ ⊗ _} x) (γ , _) h = nothing-lost x γ h

-- The draws don't change the amount.
still-there : (Q : Program Γ) (x : Var Γ nat) (s : Supply) (γ : Envᴸ Γ) → valueᴸ (at-end Q x s γ) (Point.numbers (at-test Q s γ)) ≡ valueᴸ x γ
still-there (draw _ _ _ Q) x s γ = still-there Q (there x) _ _
still-there (test _ _ _)   x s γ = refl

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  module _ (p : Package e f) (s : Supply) (γ : Envᴸ Δ) (t : Target {e = e} {f = f} (checked p) γ) where

    private
      P = at-test (Package.program p) s γ
      x = at-end (Package.program p) (Package.owed p) s γ

    same-list : gathered-but P x ≡ keys-indexed P
    same-list = cong distinct-indexed (nothing-lost x (Point.numbers P)
      (trans (cong keysᴺ (trans (still-there (Package.program p) (Package.owed p) s γ) (snd t))) (numeral-has-none (fst t))))

    -- The list that CA19F defines
    same-as-defined : gathered-but P x ≡ keys-of P
    same-as-defined = trans same-list (same-keys P)

  ----------------------------------------------------------------------
  -- 3. THE SAME CLIENT

  module _ (k m : Nat) where

    same-quick : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) → ask-quick k m o s γ a ≡ Installed.ask-quick k m o s γ
    same-quick (checked p)  s γ (number t) = trans (cong (quick-on k m (fst t) (at-test (Package.program p) s γ)) (same-list p s γ t))
      (cong (λ r → Installed.quick k m r (tree (checked p) s γ)) (same-route (checked p) s γ t))
    same-quick (ordinary _) s γ (number _) = refl
    same-quick (checked _)  s γ computed   = refl
    same-quick (ordinary _) s γ computed   = refl

    same-outcome : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) → ask k m o s γ a ≡ Installed.ask k m o s γ
    same-outcome (checked p)  s γ (number t) = trans (cong (whole-on k m (fst t) (at-test (Package.program p) s γ)) (same-list p s γ t))
      (cong (λ r → Installed.whole k m r (tree (checked p) s γ)) (same-route (checked p) s γ t))
    same-outcome (ordinary _) s γ (number _) = refl
    same-outcome (checked _)  s γ computed   = refl
    same-outcome (ordinary _) s γ computed   = refl

    module _ (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) where

      -- So it is right for the ordinary search, which starts with nothing decided.
      answers-right : fst (ask-quick k m o s γ a) ≡ answers (search m [] (tree o s γ))
      answers-right = trans (cong fst (same-quick o s γ a)) (Landed.answers-right k m o s γ)

      told-right : Right (snd (ask-quick k m o s γ a)) (search m [] (tree o s γ))
      told-right = subst (λ w → Right w (search m [] (tree o s γ))) (sym (cong snd (same-quick o s γ a))) (Landed.told-right k m o s γ)

      outcome-right : ask k m o s γ a ≡ search m [] (tree o s γ)
      outcome-right = trans (same-outcome o s γ a) (Landed.outcome-right k m o s γ)
