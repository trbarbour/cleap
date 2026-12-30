{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35C: answers about the chain by depth, "is it the k-th number below its bound?", with names
-- from the described draws. The outcome is the same at every supply.
module CA35C.Asked where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Link.States using (decided-here; decided-other)
open import Link.Translate using (Apart; below)
open import CA10F.Closed using () renaming (next to next-of-upTo)
open import CA31A.Stock using (Answer)
open import CA33B.Draws using (Draw; fixed; ask; rest; walk-rest)
open import CA33Q.Names using (as-bool; left-of; rest-is-left)
open import CA34A.Asked using (deep; deep-below; deep-apart; named-deep)
open import CA34B.Sites using (Site; place; next)
open import CA34Q.Mapped using (question; go-on)
open import CA35C.Chain

------------------------------------------------------------------------
-- 1. Answers by depth

data Which : Set where
  first second third : Which

Depth : Set
Depth = Which × Nat                 -- the draw, and how far below its bound

Answers : Set
Answers = List (Depth × Answer)

same-draw : (w w′ : Which) → Dec (w ≡ w′)
same-draw first  first  = yes refl
same-draw second second = yes refl
same-draw third  third  = yes refl
same-draw first  second = no λ ()
same-draw first  third  = no λ ()
same-draw second first  = no λ ()
same-draw second third  = no λ ()
same-draw third  first  = no λ ()
same-draw third  second = no λ ()

if-both : {P Q A : Set} → Dec P → Dec Q → A → A → A
if-both (yes _) (yes _) a b = a
if-both _       _       a b = b

-- The first answer counts, as in the runtime.
answer-to : Answers → Which → Nat → Maybe Bool
answer-to []                   w k = nothing
answer-to (((w′ , k′) , a) ∷ l) w k = if-both (same-draw w w′) (k ≟ k′) (just (as-bool a)) (answer-to l w k)

-- What the answers leave of a draw up to m, and the outcome. There is no name in it.
left-by : Answers → Which → Nat → Draw
left-by l w m = left-of (λ v → answer-to l w (m - v)) m

expected : Answers → (b t fuel : Nat) → Outcome (Nat × Nat)
expected l b t fuel = loops t (left-by l first b) (left-by l second) (left-by l third) fuel

------------------------------------------------------------------------
-- 2. The names, from the description

site : Supply → (b t : Nat) → Which → Site
site s b t first  = site-x s b t
site s b t second = site-y s b t
site s b t third  = site-z s b t

add : Maybe ID → Answer → Decisions → Decisions
add nothing  a δ = δ
add (just i) a δ = (i , as-bool a) ∷ δ

names : Supply → (b t : Nat) → Answers → Decisions
names s b t []                  = []
names s b t (((w , k) , a) ∷ l) = add (question (site s b t w) k) a (names s b t l)

module _ (s : Supply) (b t : Nat) where

  at : Which → Supply
  at w = place (site s b t w)

  private
    steps : (w : Which) (r : Supply) → next (site s b t w) r ≡ next-of-upTo r
    steps first  r = refl
    steps second r = refl
    steps third  r = refl

    same-depth : (w : Which) (k : Nat) (r : Supply) → go-on (site s b t w) k r ≡ deep k r
    same-depth w zero    r = refl
    same-depth w (suc k) r = trans (cong (go-on (site s b t w) k) (steps w r)) (same-depth w k (next-of-upTo r))

  key-is : (w : Which) (k : Nat) → question (site s b t w) k ≡ just (deep k (at w))
  key-is first  k = cong just (same-depth first k _)
  key-is second k = cong just (same-depth second k _)
  key-is third  k = cong just (same-depth third k _)

  private
    clash : (w w′ : Which) (k k′ : Nat) → Apart (below (at w)) (below (at w′)) → deep k (at w) ≡ deep k′ (at w′) → ⊥
    clash w w′ k k′ h e = h _ (deep-below k (at w)) (subst (Below (at w′)) (sym e) (deep-below k′ (at w′)))

  -- Two questions never share a name. That two draws don't comes from the evidence.
  one-question : (w w′ : Which) (k k′ : Nat) → deep k (at w) ≡ deep k′ (at w′) → (w ≡ w′) × (k ≡ k′)
  one-question first  first  k k′ e = refl , deep-apart k k′ _ e
  one-question second second k k′ e = refl , deep-apart k k′ _ e
  one-question third  third  k k′ e = refl , deep-apart k k′ _ e
  one-question first  second k k′ e = ⊥-elim (clash first second k k′ (x-y s b t) e)
  one-question first  third  k k′ e = ⊥-elim (clash first third k k′ (x-z s b t) e)
  one-question second third  k k′ e = ⊥-elim (clash second third k k′ (y-z s b t) e)
  one-question second first  k k′ e = ⊥-elim (clash first second k′ k (x-y s b t) (sym e))
  one-question third  first  k k′ e = ⊥-elim (clash first third k′ k (x-z s b t) (sym e))
  one-question third  second k k′ e = ⊥-elim (clash second third k′ k (y-z s b t) (sym e))

  found : (l : Answers) (w : Which) (k : Nat) → decided (deep k (at w)) (names s b t l) ≡ answer-to l w k
  found []                    w k = refl
  found (((w′ , k′) , a) ∷ l) w k = subst (λ m → decided (deep k (at w)) (add m a (names s b t l)) ≡ answer-to (((w′ , k′) , a) ∷ l) w k) (sym (key-is w′ k′)) here
    where
    here : decided (deep k (at w)) ((deep k′ (at w′) , as-bool a) ∷ names s b t l) ≡ answer-to (((w′ , k′) , a) ∷ l) w k
    here with same-draw w w′ | k ≟ k′
    ... | yes e | yes d = trans (cong (λ i → decided i ((deep k′ (at w′) , as-bool a) ∷ names s b t l)) (trans (cong (λ w → deep k (at w)) e) (cong (λ k → deep k (at w′)) d)))
                            (decided-here (deep k′ (at w′)) (as-bool a) (names s b t l))
    ... | yes _ | no n  = trans (decided-other _ _ (as-bool a) (names s b t l) λ e → n (snd (one-question w w′ k k′ e))) (found l w k)
    ... | no n  | yes _ = trans (decided-other _ _ (as-bool a) (names s b t l) λ e → n (fst (one-question w w′ k k′ e))) (found l w k)
    ... | no n  | no _  = trans (decided-other _ _ (as-bool a) (names s b t l) λ e → n (fst (one-question w w′ k k′ e))) (found l w k)

  rest-is : (l : Answers) (w : Which) (m : Nat) → rest (names s b t l) (at w) m ≡ left-by l w m
  rest-is l w m = rest-is-left m (at w) (names s b t l) _ λ v i n → trans (cong (λ i → decided i (names s b t l)) (named-deep m (at w) v n)) (found l w (m - v))

------------------------------------------------------------------------
-- 3. Loops with equal continuations. `Offers P d` says that all numbers of d have the property P.

Offers : (Nat → Set) → Draw → Set
Offers P (fixed v) = P v
Offers P (ask v d) = P v × Offers P d

always : {P : Nat → Set} → ((v : Nat) → P v) → (d : Draw) → Offers P d
always h (fixed v) = h v
always h (ask v d) = h v , always h d

walk-offered : {A : Set} (P : Nat → Set) (f : Nat) (d : Draw) (K K′ : Nat → Nat → Outcome A) → Offers P d → ((v g : Nat) → P v → K v g ≡ K′ v g) → walk-rest f d K ≡ walk-rest f d K′
walk-offered P f       (fixed v) K K′ p       h = h v f p
walk-offered P zero    (ask v d) K K′ p       h = refl
walk-offered P (suc f) (ask v d) K K′ (p , q) h = join≡ (h v f p) (walk-offered P f d K K′ q h)
  where
  join≡ : {A : Set} {o o′ u u′ : Outcome A} → o ≡ o′ → u ≡ u′ → join o u ≡ join o′ u′
  join≡ refl refl = refl

-- The theorem: rows, their order and the status, at every supply and every fuel
derived : (l : Answers) (b t fuel : Nat) (s : Supply) → search fuel (names s b t l) (tree-at s b t) ≡ expected l b t fuel
derived l b t fuel s = trans (searched s b t fuel (names s b t l))
  (trans (cong (λ d → loops t d (rest δ (at s b t second)) (rest δ (at s b t third)) fuel) (rest-is s b t l first b))
  (walk-offered (λ _ → ⊤) fuel (left-by l first b) _ _ (always (λ _ → tt) (left-by l first b)) λ x f _ →
    trans (cong (λ d → walk-rest f d λ y f → walk-rest f (rest δ (at s b t third) y) _) (rest-is s b t l second x))
    (walk-offered (λ _ → ⊤) f (left-by l second x) _ _ (always (λ _ → tt) (left-by l second x)) λ y g _ → cong (λ d → walk-rest g d _) (rest-is s b t l third y))))
  where
  δ = names s b t l
