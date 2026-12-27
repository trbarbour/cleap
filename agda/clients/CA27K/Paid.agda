{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27K, the queries: x + (p + 2) y = t, for every p, target, bounds and fuel, and with
-- p = 0 CA11H's generated `change`. The label holds all four numbers of the query.
module CA27K.Paid where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Outcome; outcome; answers; status; _≤_)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic using (_≤ᵇ_; choose)
open import CA13D.Draws using (request; ended)
open import CA13D.Threshold using (affordable)
open import CA13D.General using (pays; size; count; counted; general)
open import CA24G.Runs using (within)
open import CA25M.Updates using (skip; new-coins)
open import CA25M.Right using (new-right; held-grows; joined; held; paid; change-is)
open import CA27K.Accept
open import CA27K.Safe

data Query : Set where
  paying : (p t b c : Nat) → Query

------------------------------------------------------------------------
-- Is it the same query?

equal : Nat → Nat → Bool
equal m n = choose (m ≤ᵇ n) (n ≤ᵇ m) false

same : Query → Query → Bool
same (paying p t b c) (paying p′ t′ b′ c′) = choose (equal t t′) (choose (equal b b′) (choose (equal c c′) (equal p p′) false) false) false

private
  open import CA13D.Arithmetic using (Means; tested; test-true)
  open import Kics.Runtime using (≤-refl)

  both-ways : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  both-ways zero    zero    l k = refl
  both-ways (suc m) (suc n) l k = cong suc (both-ways m n l k)

  both : (d e : Bool) → choose d e false ≡ true → (d ≡ true) × (e ≡ true)
  both true  e h = refl , h
  both false e ()

  equal-right : (m n : Nat) → equal m n ≡ true → m ≡ n
  equal-right m n h = by (both (m ≤ᵇ n) (n ≤ᵇ m) h)
    where
    by : ((m ≤ᵇ n) ≡ true) × ((n ≤ᵇ m) ≡ true) → m ≡ n
    by (e , e′) = both-ways m n (subst (Means m n) e (tested m n)) (subst (Means n m) e′ (tested n m))

  equal-self : (n : Nat) → equal n n ≡ true
  equal-self n = trans (cong (λ d → choose d (n ≤ᵇ n) false) (test-true n n (≤-refl n))) (test-true n n (≤-refl n))

same-right : (q q′ : Query) → same q q′ ≡ true → q ≡ q′
same-right (paying p t b c) (paying p′ t′ b′ c′) h = by (both (equal t t′) _ h)
  where
  by : (equal t t′ ≡ true) × (choose (equal b b′) (choose (equal c c′) (equal p p′) false) false ≡ true) → paying p t b c ≡ paying p′ t′ b′ c′
  by (e₁ , h₁) = by₁ (both (equal b b′) _ h₁)
    where
    by₁ : (equal b b′ ≡ true) × (choose (equal c c′) (equal p p′) false ≡ true) → paying p t b c ≡ paying p′ t′ b′ c′
    by₁ (e₂ , h₂) = by₂ (both (equal c c′) _ h₂)
      where
      by₂ : (equal c c′ ≡ true) × (equal p p′ ≡ true) → paying p t b c ≡ paying p′ t′ b′ c′
      by₂ (e₃ , e₄) = trans (cong (λ t → paying p t b c) (equal-right t t′ e₁)) (trans (cong (λ b → paying p t′ b c) (equal-right b b′ e₂))
        (trans (cong (λ c → paying p t′ b′ c) (equal-right c c′ e₃)) (cong (λ p → paying p t′ b′ c′) (equal-right p p′ e₄))))

same-self : (q : Query) → same q q ≡ true
same-self (paying p t b c) = all (equal-self t) (equal-self b) (equal-self c) (equal-self p)
  where
  all : {d₁ d₂ d₃ d₄ : Bool} → d₁ ≡ true → d₂ ≡ true → d₃ ≡ true → d₄ ≡ true → choose d₁ (choose d₂ (choose d₃ d₄ false) false) false ≡ true
  all refl refl refl refl = refl

------------------------------------------------------------------------
-- The search, and the server. The server keeps nothing: all it needs is in the request.

found : Query → Nat → Outcome (Nat × Nat)
found (paying p t b c) fuel = request (suc p) t b c fuel

serve : Query → (start limit : Nat) → Message Query (Nat × Nat)
serve (paying p t b c) start limit = message (paying p t b c) start limit (pays (suc p) t (new-coins start (affordable p t b c limit))) (ended ((b + c) ≤ᵇ limit))

goes-on : (q : Query) (f f′ : Nat) → f ≤ f′ → Begins (answers (found q f)) (answers (found q f′))
goes-on (paying p t b c) f f′ l = subst (λ o → Begins (answers o) (answers (request (suc p) t b c f′))) (sym (general p t b c f))
  (subst (λ o → Begins (paid p t b c f) (answers o)) (sym (general p t b c f′)) (begins (all f) (all f′)))
  where
  all : (g : Nat) → size (paid p t b c g) ≡ held p t b c g
  all g = counted (suc p) t (affordable p t b c g)
  begins : size (paid p t b c f) ≡ held p t b c f → size (paid p t b c f′) ≡ held p t b c f′ → Begins (paid p t b c f) (paid p t b c f′)
  begins e e′ = subst (_≤ size (paid p t b c f′)) (sym e) (subst (held p t b c f ≤_) (sym e′) (held-grows p t b c f f′ l)) ,
    trans (cong (λ n → paid p t b c f ++ skip n (paid p t b c f′)) e) (joined p t b c f f′ l)

honest : (q : Query) (start limit : Nat) → Honest same same-right found goes-on (serve q start limit)
honest (paying p t b c) start limit = trans (new-right (suc p) t start (affordable p t b c limit)) (cong (λ o → skip start (answers o)) (sym (general p t b c limit))) ,
  sym (request-status (suc p) t b c limit)
  where
  open import CA13D.Draws using (request-status)

-- For p = 0 the replies are those of the generated search.
change-served : (t b c start limit : Nat) → serve (paying 0 t b c) start limit
              ≡ message (paying 0 t b c) start limit (skip start (answers (result tied t b c limit))) (status (result tied t b c limit))
change-served t b c start limit = trans (parts (honest (paying 0 t b c) start limit)) (cong (λ o → message (paying 0 t b c) start limit (skip start (answers o)) (status o)) (sym (change-is t b c limit)))
  where
  parts : {vs : List (Nat × Nat)} {vs′ : List (Nat × Nat)} {s s′ : _} → (vs ≡ vs′) × (s ≡ s′) → message (paying 0 t b c) start limit vs s ≡ message (paying 0 t b c) start limit vs′ s′
  parts (refl , refl) = refl
