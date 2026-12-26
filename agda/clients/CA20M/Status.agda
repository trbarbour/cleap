{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M, the theorem: if a guard's sum asks for both drawn numbers, and the draws share
-- no key, the search of the guarded tree is complete exactly if the fuel is at least the two
-- bounds together. This holds for every such sum, target, supply and set of given numbers.
--
-- The proof follows the search along the items of the sum. Each draw is either waiting, and
-- will cost its bound, or known, and costs nothing any more. Whether the sum is right is seen
-- only behind the last item. That is why a wrong number never makes the search shorter.
module CA20M.Status where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Supplies using (Below)
open import Kics.Examples using (upToᴸ)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; Var; here; there; nat; _⊗_)
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (walk; drawn; followed; Reaches; Open; Keeps; module Places)
open import CA13D.Arithmetic using (_≤ᵇ_; Means; tested; test-true; test-false; more; +-comm; +-zero)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Draws using (ended)
open import CA15E.Prune using (erase)
open import CA18B.Syntax using (Sum; guarded)
open import CA18B.Hints using (Item; unit; at; items; Left; less-one; items-tree; number-tree)
open import CA18B.Justified using (erased; plain-erased)
open import CA19H.Rule using (rule)
open import CA20M.Asked

------------------------------------------------------------------------
-- The status alone. A tree without its answers is searched in the same way.

blank : {A : Set} → Tree A → Tree A
blank (ret _)        = fail
blank (choice i l r) = choice i (blank l) (blank r)
blank fail           = fail

private
  no-answers : {A : Set} {o p : Outcome A} {q r : Status} → o ≡ outcome [] q → p ≡ outcome [] r → join o p ≡ outcome [] (both q r)
  no-answers refl refl = refl

blank-status : {A : Set} (f : Nat) (δ : Decisions) (t : Tree A) → search f δ (blank t) ≡ outcome [] (status (search f δ t))
blank-status f δ (ret _)        = refl
blank-status f δ fail           = refl
blank-status f δ (choice i l r) = by (decided i δ) f
  where
  by : (m : Maybe Bool) (f : Nat) → searchC m f δ i (blank l) (blank r) ≡ outcome [] (status (searchC m f δ i l r))
  by (just false) f       = blank-status f δ l
  by (just true)  f       = blank-status f δ r
  by nothing      zero    = refl
  by nothing      (suc f) = no-answers (blank-status f _ l) (blank-status f _ r)

-- Complete from `price` on
said : {A : Set} → Nat → Nat → Outcome A
said price f = outcome [] (ended (price ≤ᵇ f))

walk-said : {A : Set} (c f m : Nat) → walk {A} f m (λ _ g → said c g) ≡ said (m + c) f
walk-said c f       zero    = refl
walk-said c zero    (suc m) = refl
walk-said c (suc f) (suc m) = trans (cong (join (said c f)) (walk-said c f m)) (cong (outcome []) (by (c ≤ᵇ f) (tested c f)))
  where
  by : (d : Bool) → Means c f d → both (ended d) (ended ((m + c) ≤ᵇ f)) ≡ ended ((m + c) ≤ᵇ f)
  by true  p = refl
  by false p = sym (cong ended (test-false (m + c) f (≤-trans (suc f) c (m + c) p (more m c))))

------------------------------------------------------------------------
-- One draw, at some point of the search

data At (s : Supply) (m : Nat) (δ : Decisions) : Set where
  waiting : Open s δ → At s m δ
  known   : (v : Nat) → Reaches s m v δ → At s m δ

price : {s : Supply} {m : Nat} {δ : Decisions} → At s m δ → Nat
price {m = m} (waiting _) = m
price         (known _ _) = 0

-- What still waits has to be asked for by the rest of the sum.
Due : {s : Supply} {m : Nat} {δ : Decisions} → At s m δ → Bool → Set
Due (waiting _) b = b ≡ true
Due (known _ _) b = ⊤

private
  false-isn't : false ≡ true → ⊥
  false-isn't ()

  numeral : (m : Nat) → observeNat (numᴸ m) ≡ ret m
  numeral zero    = refl
  numeral (suc m) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (numeral m)

-- A number of the guard is what its role says. `d` and `e` are the places of the draws.
Stands : (d e : Supply) (b c : Nat) → Role → Natᴸ → Set
Stands d e b c first  a = a ≡ upToᴸ d (numᴸ b)
Stands d e b c second a = a ≡ upToᴸ e (numᴸ c)
Stands d e b c given  a = Σ Nat λ n → a ≡ numᴸ n

All-stand : (d e : Supply) (b c : Nat) (Γ : Ctx) → Envᴸ Γ → Roles Γ → Set
All-stand d e b c ∅             γ       ρ       = ⊤
All-stand d e b c (Γ ▸ nat)     (γ , a) (ρ , r) = All-stand d e b c Γ γ ρ × Stands d e b c r a
All-stand d e b c (Γ ▸ (_ ⊗ _)) (γ , _) ρ       = All-stand d e b c Γ γ ρ

private
  one-stands : (d e : Supply) (b c : Nat) {Γ : Ctx} (γ : Envᴸ Γ) (ρ : Roles Γ) → All-stand d e b c Γ γ ρ → (x : Var Γ nat) → Stands d e b c (role-of x ρ) (valueᴸ x γ)
  one-stands d e b c (_ , _) (_ , _) (_ , s) here                  = s
  one-stands d e b c (γ , _) (ρ , _) (h , _) (there {σ = nat} x)   = one-stands d e b c γ ρ h x
  one-stands d e b c (γ , _) ρ       h       (there {σ = _ ⊗ _} x) = one-stands d e b c γ ρ h x

module _ {Γ : Ctx} (γ : Envᴸ Γ) (d e : Supply) (apart : (i : ID) → Below d i → Below e i → ⊥) (b c : Nat)
         (ρ : Roles Γ) (stand : All-stand d e b c Γ γ ρ) where

  private
    p = pairᴸ (upToᴸ d (numᴸ b)) (upToᴸ e (numᴸ c))
    T = observePair p
    module DE = Places d e apart
    module ED = Places e d (λ i u v → apart i v u)

    -- Behind the guard both numbers are known, and the pair costs nothing.
    pair-known : (v w f : Nat) (δ : Decisions) → Reaches d b v δ → Reaches e c w δ → search f δ T ≡ outcome ((v , w) ∷ []) exhausted
    pair-known v w f δ rx ry =
      trans (followed (λ a → observeNat a >>=ᵀ λ x → observeNat (upToᴸ e (numᴸ c)) >>=ᵀ λ y → ret (x , y)) (λ _ _ _ → refl) b v d f δ rx)
      (trans (cong (λ t → search f δ (t >>=ᵀ λ x → observeNat (upToᴸ e (numᴸ c)) >>=ᵀ λ y → ret (x , y))) (numeral v))
      (trans (followed (λ a → observeNat a >>=ᵀ λ y → ret (v , y)) (λ _ _ _ → refl) c w e f δ ry)
             (cong (λ t → search f δ (t >>=ᵀ λ y → ret (v , y))) (numeral w))))

    -- The other draw stays as it is while one is made.
    keep-second : (δ δ′ : Decisions) → Keeps d δ δ′ → (y : At e c δ) → Σ (At e c δ′) λ y′ → (price y′ ≡ price y) × ((q : Bool) → Due y q → Due y′ q)
    keep-second δ δ′ k (waiting o) = waiting (DE.still-open δ δ′ o k) , refl , λ _ h → h
    keep-second δ δ′ k (known v r) = known v (ED.still-reached c v δ δ′ k r) , refl , λ _ h → h

    keep-first : (δ δ′ : Decisions) → Keeps e δ δ′ → (x : At d b δ) → Σ (At d b δ′) λ x′ → (price x′ ≡ price x) × ((q : Bool) → Due x q → Due x′ q)
    keep-first δ δ′ k (waiting o) = waiting (ED.still-open δ δ′ o k) , refl , λ _ h → h
    keep-first δ δ′ k (known v r) = known v (DE.still-reached b v δ δ′ k r) , refl , λ _ h → h

    rest : Left → List (Item Γ) → Tree (Nat × Nat)
    rest o us = blank (erase (items-tree γ [] T o us))

    number : Left → List (Item Γ) → Natᴸ → Tree (Nat × Nat)
    number o us a = blank (erase (number-tree γ [] T o a us))

    -- A number that is there is subtracted, and that is all.
    counted : {r : Outcome (Nat × Nat)} (us : List (Item Γ)) (f : Nat) (δ : Decisions) → ((o : Left) → search f δ (rest o us) ≡ r)
            → (v : Nat) (o : Left) → search f δ (number o us (numᴸ v)) ≡ r
    counted us f δ h zero    o = h o
    counted us f δ h (suc v) o = counted us f δ h v (less-one o)

  along : (us : List (Item Γ)) (o : Left) (f : Nat) (δ : Decisions) (x : At d b δ) (y : At e c δ)
        → Due x (asked ρ first us) → Due y (asked ρ second us) → search f δ (rest o us) ≡ said (price x + price y) f
  along [] o f δ (waiting _) y           p q = ⊥-elim (false-isn't p)
  along [] o f δ (known _ _) (waiting _) p q = ⊥-elim (false-isn't q)
  along [] (just zero)    f δ (known v rx) (known w ry) p q = trans (cong (λ t → search f δ (blank t)) (plain-erased γ [] T T))
    (trans (blank-status f δ T) (cong (λ o → outcome [] (status o)) (pair-known v w f δ rx ry)))
  along [] (just (suc _)) f δ (known _ _)  (known _ _)  p q = refl
  along [] nothing        f δ (known _ _)  (known _ _)  p q = refl
  along (unit ∷ us) o f δ x y p q = along us (less-one o) f δ x y p q
  along (at z ∷ us) o f δ x y p q = by (role-of z ρ) (one-stands d e b c γ ρ stand z) x y p q
    where
    here-is : {a : Natᴸ} → valueᴸ z γ ≡ a → search f δ (rest o (at z ∷ us)) ≡ search f δ (number o us a)
    here-is = cong (λ a → search f δ (number o us a))
    by : (r : Role) → Stands d e b c r (valueᴸ z γ) → (x : At d b δ) (y : At e c δ) → Due x (or (is first r) (asked ρ first us)) → Due y (or (is second r) (asked ρ second us))
       → search f δ (rest o (at z ∷ us)) ≡ said (price x + price y) f
    by given  (n , s) x y p q = trans (here-is s) (counted us f δ (λ o → along us o f δ x y p q) n o)
    by first  s (known v r) y p q = trans (here-is s) (trans (followed (number o us) (λ _ _ _ → refl) b v d f δ r)
      (counted us f δ (λ o → along us o f δ (known v r) y tt q) v o))
    by first  s (waiting w) y p q = trans (here-is s) (trans (drawn (number o us) (λ _ _ _ → refl) (λ _ g → said (price y) g) b d f δ w
        λ v g ε r k → let y′ , same , due = keep-second δ ε k y in
          counted us g ε (λ o → trans (along us o g ε (known v r) y′ tt (due _ q)) (cong (λ n → said n g) same)) v o)
      (walk-said (price y) f b))
    by second s x (known w r) p q = trans (here-is s) (trans (followed (number o us) (λ _ _ _ → refl) c w e f δ r)
      (counted us f δ (λ o → along us o f δ x (known w r) p tt) w o))
    by second s x (waiting w) p q = trans (here-is s) (trans (drawn (number o us) (λ _ _ _ → refl) (λ _ g → said (price x) g) c e f δ w
        λ v g ε r k → let x′ , same , due = keep-first δ ε k x in
          counted us g ε (λ o → trans (along us o g ε x′ (known v r) (due _ p) tt) (cong (λ n → said n g) (trans (+-zero (price x′)) same))) v o)
      (trans (walk-said (price x) f c) (cong (λ n → said n f) (+-comm c (price x)))))

  both-asked : (g : Sum Γ) (s : Supply) (t m : Nat) → asks-both ρ g ≡ true → status (search m [] (guarded g s t γ p)) ≡ rule b c m
  both-asked g s t m h = trans (cong (λ u → status (search m [] u)) (sym (erased g s t γ p [])))
    (cong status (trans (sym (blank-status m [] (erase (items-tree γ [] T (just t) (items g))))) (along (items g) (just t) m [] (waiting λ _ _ → refl) (waiting λ _ _ → refl) (left-of h) (right-of (asked ρ first (items g)) h))))
    where
    left-of : {q r : Bool} → and q r ≡ true → q ≡ true
    left-of {true} _ = refl
    right-of : (q : Bool) {r : Bool} → and q r ≡ true → r ≡ true
    right-of true e = e
