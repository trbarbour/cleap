{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36P, the theorems, for every offer, supply, environment, amount, budget, fuel, path and all decisions. The clients that
-- settle get the very route that they read back before, so all that they say is the same (1). For `bundle` that is what CA34A's
-- loops describe (2). GivenAmount after decisions needs a list of keys. Decisions leave a numeral as it is. So the
-- amount can still be left out, and the list is that of the numbers after the decisions, key for key (3). With it the
-- outcome is the ordinary search's (4), and without decisions the reply is GivenAmount's (5).
module CA36P.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime hiding (run ; Verdict ; both)
open import Kics.Types
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ ; valueᴸ)
open import Meaning.Demand using (Ctx ; ∅ ; _▸_ ; nat ; _⊗_ ; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (Told)
open import CA18B.Justified using (erased)
import CA19F.Client as Installed
open import CA19F.Package using (Offer ; checked ; ordinary ; Package ; Route ; hints-for ; plain ; route ; tree)
open import CA19F.Program using (Point ; point ; at-test ; keys-of)
open import CA19F.Queries using (bundle-offer)
open import CA20F.Judge using (Verdict ; it-is ; Right)
open import CA20F.Use using (all-draws ; Evidence ; priced ; report-with)
open import CA21L.Distinct using (distinct-indexed ; keys-indexed ; same-keys)
open import CA22O.Right using (same-made)
open import CA22O.Use using (made-on)
open import CA23Q.Use using (settled-late)
open import CA26O.Right using (module AnyList)
open import CA27B.Right using (guard-at)
open import CA28O.Preset
open import CA28O.PresetRight using (same-search)
open import CA28O.Right using (Fits ; fits-after)
open import CA28O.Use using (ask-tried-after ; tried)
open import CA31B.Right using (tried-settled)
open import CA31B.Settle using (settle-tried ; whole)
open import CA31Q.Join using (ask-joined ; joined)
open import CA31Q.Right using (ask-joined-right)
open import CA34A.Asked using (expected) renaming (Said to Answers)
open import CA34P.Right using (same-route)
open import CA34Q.Mapped using (numbers ; derived-names)
import CA35A.Settling as Before
open import CA35P.Right using (numeral-has-none ; nothing-lost ; still-there ; outcome-right ; same-quick)
import CA35P.Skip as Given
open import CA36P.Caller

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  ----------------------------------------------------------------------
  -- 1. THE CLIENTS THAT SETTLE

  route-same : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) → route-of o s γ a ≡ route o s γ
  route-same o s γ (number t) = same-route o s γ t
  route-same o s γ computed   = refl

  module _ (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) (δ : Decisions) where

    settle-same : (p : Assignment) → settle k m o s γ a δ p ≡ settle-tried k m o s γ δ p
    settle-same p = cong (λ r → whole k m p (route-after δ r) (tree-after δ (tree o s γ))) (route-same o s γ a)

    settle-right : (p : Assignment) → settle k m o s γ a δ p ≡ search m δ (tree o s γ)
    settle-right p = trans (settle-same p) (tried-settled k m o s γ δ p)

    first-same : (p : Assignment) → first k m o s γ a δ p ≡ ask-tried-after k m o s γ δ p
    first-same p = cong (λ r → tried k m p (route-after δ r) (tree-after δ (tree o s γ))) (route-same o s γ a)

    hunt-same : (n r : Nat) (g : Assignment) → hunt k m o s γ a δ n r g ≡ ask-joined k m n r g o s γ δ
    hunt-same n r g = cong (λ r′ → joined k m n r g (route-after δ r′) (tree-after δ (tree o s γ))) (route-same o s γ a)

    hunt-right : (n r : Nat) (g : Assignment) → hunt k m o s γ a δ n r g ≡ search m δ (tree o s γ)
    hunt-right n r g = trans (hunt-same n r g) (ask-joined-right k m n r g o s γ δ)

------------------------------------------------------------------------
-- 2. CA35A'S BUNDLE. The number t is the target by `refl`, for all arguments.

the-number : (b t c : Nat) → Amount bundle-offer (numbers b t c)
the-number b t c = number (t , refl)

module _ (b t c fuel : Nat) (s : Supply) (k : Nat) (p : Assignment) (l : Answers) where

  private
    δ = derived-names s b t c l

  bundle-settled : Outcome (Nat × Nat)
  bundle-settled = settle k fuel bundle-offer s (numbers b t c) (the-number b t c) δ p

  bundle-first : List (Nat × Nat) × Verdict
  bundle-first = first k fuel bundle-offer s (numbers b t c) (the-number b t c) δ p

  -- CA35A's client, and so the loops: rows, their order, repetitions and the status
  bundle-as-before : bundle-settled ≡ Before.settled b t c fuel s k p l
  bundle-as-before = settle-same k fuel bundle-offer s (numbers b t c) (the-number b t c) δ p

  bundle-right : bundle-settled ≡ expected l b t c fuel
  bundle-right = trans bundle-as-before (Before.settled-right b t c fuel s k p l)

  first-as-before : bundle-first ≡ Before.quick b t c fuel s k p l
  first-as-before = first-same k fuel bundle-offer s (numbers b t c) (the-number b t c) δ p

  first-rows : fst bundle-first ≡ answers (expected l b t c fuel)
  first-rows = trans (cong fst first-as-before) (Before.quick-rows b t c fuel s k p l)

  first-right : Right (snd bundle-first) (expected l b t c fuel)
  first-right = subst (λ q → Right (snd q) (expected l b t c fuel)) (sym first-as-before) (Before.quick-right b t c fuel s k p l)

------------------------------------------------------------------------
-- 3. WHICH LISTS MUST BE THE SAME

-- Decisions leave a numeral as it is.
numeral-stays : (δ : Decisions) (n : Nat) → resolve δ (numᴸ n) ≡ numᴸ n
numeral-stays δ zero    = refl
numeral-stays δ (suc n) = cong sucᴸ (numeral-stays δ n)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (p : Package e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

  private
    P = at-test (Package.program p) s γ
    x = Given.at-end (Package.program p) (Package.owed p) s γ

  -- The amount can be left out if it is a numeral after the decisions, even if it had a choice before.
  list-if : (n : Nat) → resolve δ (valueᴸ (Package.owed p) γ) ≡ numᴸ n → Given.gathered-but (resolve-point δ P) x ≡ keys-indexed (resolve-point δ P)
  list-if n h = cong distinct-indexed (nothing-lost x (resolve-all δ (Point.scope P) (Point.numbers P))
    (trans (cong keysᴺ (trans (value-after δ (Point.numbers P) x) (trans (cong (resolve δ) (still-there (Package.program p) (Package.owed p) s γ)) h))) (numeral-has-none n)))
    where open import CA18B.Hints using (keysᴺ)

  -- A number that is given is one before and after.
  list-after : (n : Nat) → valueᴸ (Package.owed p) γ ≡ numᴸ n → Given.gathered-but (resolve-point δ P) x ≡ keys-indexed (resolve-point δ P)
  list-after n h = list-if n (trans (cong (resolve δ) h) (numeral-stays δ n))

-- For the settled outcome the solver's own list doesn't matter at all, if the status is priced by either of the landed lists.
-- So only what is said at once needs the same list.
any-list : (k m t : Nat) (P : Point) (ks : List ID) (v : Evidence) → settled-late m (priced v P) (made-on k m true ks t P) ≡ search m [] (guard-at t P)
any-list k m t P ks v = trans (cong (settled-late m (priced v P)) (same-made k m true ks t P)) (trans (A.settled-once v) (trans (A.outcome-is v)
  (cong (search m []) (erased (Point.sum P) (Point.supply P) t (Point.numbers P) (Point.after P) ks))))
  where module A = AnyList k m t P ks

------------------------------------------------------------------------
-- 4. GIVENAMOUNT AFTER DECISIONS

module _ (k m : Nat) where

  -- The installed client on any route with its tree
  installed-right : (r : Route) (T : Tree (Nat × Nat)) → Fits r T → Installed.whole k m r T ≡ search m [] T
  installed-right plain           T _    = refl
  installed-right (hints-for t P) _ refl = trans (cong (λ ks → settled-late m (just ks) (made-on k m true ks t P)) (same-keys P)) (any-list k m t P (keys-of P) all-draws)

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

    after-same : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) (δ : Decisions) → ask-after k m o s γ a δ ≡ Installed.whole k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
    after-same (checked p)  s γ (number t) δ =
      trans (cong (Given.whole-on k m (fst t) (resolve-point δ (at-test (Package.program p) s γ))) (list-after p s γ δ (fst t) (snd t)))
        (cong (λ r → Installed.whole k m (route-after δ r) (tree-after δ (tree (checked p) s γ))) (same-route (checked p) s γ t))
    after-same (ordinary _) s γ (number _) δ = refl
    after-same (checked _)  s γ computed   δ = refl
    after-same (ordinary _) s γ computed   δ = refl

    quick-after-same : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) (δ : Decisions) → quick-after k m o s γ a δ ≡ Installed.quick k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
    quick-after-same (checked p)  s γ (number t) δ =
      trans (cong (Given.quick-on k m (fst t) (resolve-point δ (at-test (Package.program p) s γ))) (list-after p s γ δ (fst t) (snd t)))
        (cong (λ r → Installed.quick k m (route-after δ r) (tree-after δ (tree (checked p) s γ))) (same-route (checked p) s γ t))
    quick-after-same (ordinary _) s γ (number _) δ = refl
    quick-after-same (checked _)  s γ computed   δ = refl
    quick-after-same (ordinary _) s γ computed   δ = refl

    module _ (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) (δ : Decisions) where

      after-right : ask-after k m o s γ a δ ≡ search m δ (tree o s γ)
      after-right = trans (after-same o s γ a δ) (trans (installed-right (route-after δ (route o s γ)) (tree-after δ (tree o s γ)) (fits-after o s γ δ)) (sym (same-search δ m (tree o s γ))))

      -- So the two ways to settle agree, for any path.
      both-ways : (p : Assignment) → settle k m o s γ a δ p ≡ ask-after k m o s γ a δ
      both-ways p = trans (settle-right k m o s γ a δ p) (sym after-right)

------------------------------------------------------------------------
-- 5. WITHOUT DECISIONS IT IS GIVENAMOUNT

resolve-none : (a : Natᴸ) → resolve [] a ≡ a
resolve-none zeroᴸ           = refl
resolve-none (sucᴸ a)        = cong sucᴸ (resolve-none a)
resolve-none (choiceᴺ i l r) = both (resolve-none l) (resolve-none r)
  where
  both : {l l′ r r′ : Natᴸ} → l ≡ l′ → r ≡ r′ → choiceᴺ i l r ≡ choiceᴺ i l′ r′
  both refl refl = refl
resolve-none failᴺ           = refl

pair-none : (q : Pairᴸ) → resolve-pair [] q ≡ q
pair-none (pairᴸ a b)     = both (resolve-none a) (resolve-none b)
  where
  both : {a a′ b b′ : Natᴸ} → a ≡ a′ → b ≡ b′ → pairᴸ a b ≡ pairᴸ a′ b′
  both refl refl = refl
pair-none (choiceᴾ i l r) = both (pair-none l) (pair-none r)
  where
  both : {l l′ r r′ : Pairᴸ} → l ≡ l′ → r ≡ r′ → choiceᴾ i l r ≡ choiceᴾ i l′ r′
  both refl refl = refl
pair-none failᴾ           = refl

all-none : (Γ : Ctx) (γ : Envᴸ Γ) → resolve-all [] Γ γ ≡ γ
all-none ∅             γ       = refl
all-none (Γ ▸ nat)     (γ , a) = both (all-none Γ γ) (resolve-none a)
  where
  both : {γ γ′ : Envᴸ Γ} {a a′ : Natᴸ} → γ ≡ γ′ → a ≡ a′ → (γ , a) ≡ (γ′ , a′)
  both refl refl = refl
all-none (Γ ▸ (_ ⊗ _)) (γ , q) = cong (_, q) (all-none Γ γ)

point-none : (P : Point) → resolve-point [] P ≡ P
point-none P = both (all-none (Point.scope P) (Point.numbers P)) (pair-none (Point.after P))
  where
  both : {γ γ′ : Envᴸ (Point.scope P)} {q q′ : Pairᴸ} → γ ≡ γ′ → q ≡ q′ → point (Point.sum P) (Point.supply P) γ q ≡ point (Point.sum P) (Point.supply P) γ′ q′
  both refl refl = refl

route-none : (r : Route) → route-after [] r ≡ r
route-none (hints-for t P) = cong (hints-for t) (point-none P)
route-none plain           = refl

tree-none : {A : Set} (T : Tree A) → tree-after [] T ≡ T
tree-none (ret v)        = refl
tree-none (choice i l r) = both (tree-none l) (tree-none r)
  where
  both : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  both refl refl = refl
tree-none fail           = refl

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) where

  as-given : ask-after k m o s γ a [] ≡ Given.ask k m o s γ a
  as-given = trans (after-right k m o s γ a []) (sym (outcome-right k m o s γ a))

  quick-as-given : quick-after k m o s γ a [] ≡ Given.ask-quick k m o s γ a
  quick-as-given = trans (quick-after-same k m o s γ a []) (trans (trans (cong (λ r → Installed.quick k m r (tree-after [] (tree o s γ))) (route-none (route o s γ)))
    (cong (Installed.quick k m (route o s γ)) (tree-none (tree o s γ)))) (sym (same-quick k m o s γ a)))

  settle-as-given : (p : Assignment) → settle k m o s γ a [] p ≡ Given.ask k m o s γ a
  settle-as-given p = trans (settle-right k m o s γ a [] p) (sym (outcome-right k m o s γ a))
