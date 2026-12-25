{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15C: a client written against the signature. It tells constraints, opens
-- private unknowns and closes them, and then asks whether something is possible. Any
-- two solvers that decide the question give one answer.
module CA15C.Client where

open import Kics.Base
open import Kics.Bag using (subst)
open import CA13H.Language using (_⇔_)
open import CA15C.Signature

-- An answer doesn't show the witness.
data Answer : Set where
  yes no unknown : Answer

Known : Answer → Set
Known yes     = ⊤
Known no      = ⊤
Known unknown = ⊥

answer : {A : Set} {P : A → Set} → Verdict P → Answer
answer (confirmed _ _) = yes
answer (refuted _)     = no
answer undecided       = unknown

module _ (S : Space) where
  open Space S

  data Script (Γ : Cxt) : Set where
    done : Script Γ
    told : Con Γ → Script Γ → Script Γ
    -- The first script has one more unknown, which the second can't mention.
    some : Script (Γ ▹) → Script Γ → Script Γ

  -- What a script says of a valuation, without a solver.
  Means : (Γ : Cxt) → Script Γ → Val Γ → Set
  Means Γ done       ρ = ⊤
  Means Γ (told c s) ρ = Sat Γ ρ c × Means Γ s ρ
  Means Γ (some i s) ρ = Above S Γ (Means (Γ ▹) i) ρ × Means Γ s ρ

  module _ (D : Domain S) where
    open Domain D

    run : (Γ : Cxt) → Store Γ → Script Γ → Store Γ
    run Γ σ done       = σ
    run Γ σ (told c s) = run Γ (tell Γ σ c) s
    run Γ σ (some i s) = run Γ (hide Γ (run (Γ ▹) (fresh Γ σ) i)) s

    run-law : (Γ : Cxt) (σ : Store Γ) (s : Script Γ) (ρ : Val Γ) → In Γ ρ (run Γ σ s) ⇔ (In Γ ρ σ × Means Γ s ρ)
    run-law Γ σ done       ρ = (λ m → m , tt) , fst
    run-law Γ σ (told c s) ρ = let f , g = run-law Γ (tell Γ σ c) s ρ ; f′ , g′ = tell-law Γ σ c ρ in
      (λ m → let i , r = f m ; j , t = f′ i in j , t , r) , λ { (j , t , r) → g (g′ (j , t) , r) }
    run-law Γ σ (some i s) ρ =
      let inner = run (Γ ▹) (fresh Γ σ) i
          f , g = run-law Γ (hide Γ inner) s ρ
          f′ , g′ = hide-law Γ inner ρ
      in (λ m → let h , r = f m ; ω , j , e = f′ h ; k , w = fst (run-law (Γ ▹) (fresh Γ σ) i ω) j in
            subst (λ ρ → In Γ ρ σ) e (fst (fresh-law Γ σ ω) k) , (ω , w , e) , r) ,
         λ { (j , (ω , w , e) , r) → g (g′ (ω , snd (run-law (Γ ▹) (fresh Γ σ) i ω)
              (snd (fresh-law Γ σ ω) (subst⁻ e j) , w) , e) , r) }
      where
      subst⁻ : {ρ′ : Val Γ} → ρ′ ≡ ρ → In Γ ρ σ → In Γ ρ′ σ
      subst⁻ refl m = m

  ----------------------------------------------------------------------
  -- The question

  -- After the script `s`, can `q` hold as well?
  possible : Domain S → (Γ : Cxt) → Script Γ → Script Γ → Answer
  possible D Γ s q = answer (Domain.check D Γ (run D Γ (run D Γ (Domain.start D Γ) s) q))

  -- What each answer claims, in the meaning alone.
  Claims : (Γ : Cxt) → Script Γ → Script Γ → Answer → Set
  Claims Γ s q yes     = Σ (Val Γ) λ ρ → Means Γ s ρ × Means Γ q ρ
  Claims Γ s q no      = (ρ : Val Γ) → Means Γ s ρ → Means Γ q ρ → ⊥
  Claims Γ s q unknown = ⊤

  possible-right : (D : Domain S) (Γ : Cxt) (s q : Script Γ) → Claims Γ s q (possible D Γ s q)
  possible-right D Γ s q = by (check Γ _)
    where
    open Domain D
    first = run D Γ (start Γ) s
    by : (v : Verdict λ ρ → In Γ ρ (run D Γ first q)) → Claims Γ s q (answer v)
    by (confirmed ρ m) = let i , w = fst (run-law D Γ first q ρ) m in ρ , snd (fst (run-law D Γ (start Γ) s ρ) i) , w
    by (refuted r)     = λ ρ u w → r ρ (snd (run-law D Γ first q ρ) (snd (run-law D Γ (start Γ) s ρ) (start-in Γ ρ , u) , w))
    by undecided       = tt

  -- Two right answers that say something say the same.
  one-answer : (Γ : Cxt) (s q : Script Γ) (a b : Answer) → Claims Γ s q a → Claims Γ s q b → Known a → Known b → a ≡ b
  one-answer Γ s q yes yes c d _ _ = refl
  one-answer Γ s q no  no  c d _ _ = refl
  one-answer Γ s q yes no  (ρ , u , w) d _ _ = ⊥-elim (d ρ u w)
  one-answer Γ s q no  yes c (ρ , u , w) _ _ = ⊥-elim (c ρ u w)

  -- So the solver can be changed wherever both decide.
  agree : (D E : Domain S) (Γ : Cxt) (s q : Script Γ) → Known (possible D Γ s q) → Known (possible E Γ s q) → possible D Γ s q ≡ possible E Γ s q
  agree D E Γ s q = one-answer Γ s q _ _ (possible-right D Γ s q) (possible-right E Γ s q)

  complete-known : (D : Domain S) → Complete S D → (Γ : Cxt) (s q : Script Γ) → Known (possible D Γ s q)
  complete-known D total Γ s q = by (Domain.check D Γ _) (total Γ _)
    where
    by : {A : Set} {P : A → Set} (v : Verdict P) → Decided v → Known (answer v)
    by (confirmed _ _) _ = tt
    by (refuted _)     _ = tt

  -- And everywhere, if both are complete.
  same-answer : (D E : Domain S) → Complete S D → Complete S E → (Γ : Cxt) (s q : Script Γ) → possible D Γ s q ≡ possible E Γ s q
  same-answer D E c d Γ s q = agree D E Γ s q (complete-known D c Γ s q) (complete-known E d Γ s q)
